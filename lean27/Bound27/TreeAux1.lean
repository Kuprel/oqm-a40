import Bound27.Marked

/-!
# Helpers for `Tree.lean`: letters, rows and embeddings built from lists

* `letterCode`: the code `0, 1, 2, 3` of a letter;
* `ofList`: an embedding from a list of distinct sites with nonzero scales, and the
  criterion `ofList_toLin` for the image of a row of codes;
* `reorder`: an embedding with its standard sites permuted; `castE`: a change of the
  number of sites along an equation;
* the combinations `lin` and the Hermitian form `inner4` on codes.
-/

namespace Bound27
open Theory.HermitianCode Check Design DesignAux

namespace TreeAux
set_option linter.unusedSectionVars false

/-! ## Letters and codes -/

/-- The code of a letter. -/
def letterCode (a : Letter) : ℕ :=
  if a = 0 then 0 else if a = 1 then 1 else if a = ⟨0, 1⟩ then 2 else 3

theorem L4_letterCode : ∀ a : Letter, L4 (letterCode a) = a := by decide

theorem letterCode_lt : ∀ a : Letter, letterCode a < 4 := by decide

theorem letterCode_eq_zero : ∀ a : Letter, letterCode a = 0 ↔ a = 0 := by decide

theorem letterCode_one : letterCode 1 = 1 := by decide

theorem codeLetter_eq (a : ℕ) : codeLetter a = L4 a := rfl

theorem L4_ne_zero {a : ℕ} (ha : a < 4) : L4 a ≠ 0 ↔ a ≠ 0 := by
  rw [ne_eq, ne_eq, L4_eq_zero, Nat.mod_eq_of_lt ha]

theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) {j : ℕ} (h : j < l.length) :
    l.getD j d = l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem vec_replicate_zero (n k : ℕ) : vec n (List.replicate k 0) = 0 := by
  funext j
  simp only [vec, Pi.zero_apply, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem vec_congr {n : ℕ} {l l' : List ℕ} (h : ∀ j < n, l.getD j 0 = l'.getD j 0) :
    vec n l = vec n l' := by
  funext j
  simp only [vec, h j.val j.isLt]

theorem vec_append_left {n : ℕ} (l l' : List ℕ) (h : l.length = n) :
    vec n (l ++ l') = vec n l := by
  apply vec_congr
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
    ← List.getD_eq_getElem?_getD]

/-! ## Embeddings from lists -/

variable {ι : Type*} [DecidableEq ι]

/-- The embedding of `ss.length` standard sites at the listed sites with the listed scales. -/
def ofList (ss : List (ι × Letter)) (hnd : (ss.map Prod.fst).Nodup)
    (hne : ∀ q ∈ ss, q.2 ≠ 0) : Embed ss.length ι where
  site j := ss[j].1
  inj := by
    intro a b hab
    have ha : a.val < (ss.map Prod.fst).length := by simp
    have hb : b.val < (ss.map Prod.fst).length := by simp
    have h' : (ss.map Prod.fst)[a.val] = (ss.map Prod.fst)[b.val] := by simpa using hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h')
  scale j := ss[j].2
  scale_ne j := hne _ (List.getElem_mem _)

theorem ofList_site (ss : List (ι × Letter)) (hnd) (hne) (j : Fin ss.length) :
    (ofList ss hnd hne).site j = ss[j].1 := rfl

theorem ofList_range (ss : List (ι × Letter)) (hnd) (hne) (m : ι) :
    (∃ j, (ofList ss hnd hne).site j = m) ↔ m ∈ ss.map Prod.fst := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨ss[j], List.getElem_mem _, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    exact ⟨⟨j, hj⟩, rfl⟩

/-- The image of a row of codes under `ofList` is checked pair by pair. -/
theorem ofList_toLin [Fintype ι] (ss : List (ι × Letter)) (hnd) (hne) (l : List ℕ)
    (hl : l.length = ss.length) (y : ι → Letter)
    (h1 : ∀ q ∈ ss.zip l, q.1.2 * L4 q.2 = y q.1.1)
    (h2 : ∀ m, m ∉ ss.map Prod.fst → y m = 0) :
    (ofList ss hnd hne).toLin (vec ss.length l) = y := by
  refine Embed.toLin_eq_of _ _ _ (fun j => ?_) (fun m hm => h2 m ?_)
  · show ss[j].2 * L4 (l.getD j 0) = y ss[j].1
    have hj : j.val < l.length := by rw [hl]; exact j.isLt
    rw [getD_eq_getElem' _ _ hj]
    refine h1 (ss[j], l[j]) ?_
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [hl], by simp⟩
  · rw [← ofList_range ss hnd hne]
    rintro ⟨j, hj⟩
    exact hm j hj

/-! ## Changing the number of sites, permuting the sites -/

/-- An embedding along an equation of the numbers of sites. -/
def castE {n m : ℕ} (h : n = m) (e : Embed n ι) : Embed m ι := h ▸ e

theorem castE_toLin [Fintype ι] {n m : ℕ} (h : n = m) (e : Embed n ι) (l : List ℕ) :
    (castE h e).toLin (vec m l) = e.toLin (vec n l) := by
  subst h; rfl

theorem castE_range {n m : ℕ} (h : n = m) (e : Embed n ι) (x : ι) :
    (∃ j, (castE h e).site j = x) ↔ ∃ j, e.site j = x := by
  subst h; rfl

theorem castE_site_zero {n m : ℕ} (h : n = m) (e : Embed n ι) (h0 : 0 < m) (h0' : 0 < n) :
    (castE h e).site ⟨0, h0⟩ = e.site ⟨0, h0'⟩ := by
  subst h; rfl

theorem castE_image [Fintype ι] {n m : ℕ} (h : n = m) (e : Embed n ι) (rows : List (List ℕ)) :
    (castE h e).image (spanV m rows) = e.image (spanV n rows) := by
  subst h; rfl

/-- The standard sites taken in the order `σ`. -/
def reorder {n : ℕ} (e : Embed n ι) (σ : Fin n → Fin n) (hσ : Function.Injective σ) :
    Embed n ι where
  site := e.site ∘ σ
  inj := e.inj.comp hσ
  scale := e.scale ∘ σ
  scale_ne j := e.scale_ne (σ j)

theorem reorder_toLin [Fintype ι] {n : ℕ} (e : Embed n ι) (σ : Fin n → Fin n)
    (hσ : Function.Injective σ) (l l' : List ℕ) (hl : ∀ j : Fin n, l'.getD j 0 = l.getD (σ j) 0) :
    (reorder e σ hσ).toLin (vec n l') = e.toLin (vec n l) := by
  have hsurj : Function.Surjective σ := Finite.surjective_of_injective hσ
  refine Embed.toLin_eq_of _ _ _ (fun j => ?_) (fun m hm => ?_)
  · show e.scale (σ j) * L4 (l'.getD j 0) = e.toLin (vec n l) (e.site (σ j))
    rw [hl j, Embed.toLin_site]
    rfl
  · refine Embed.toLin_off _ _ (fun j hj => ?_)
    obtain ⟨j', rfl⟩ := hsurj j
    exact hm j' hj

theorem reorder_range {n : ℕ} (e : Embed n ι) (σ : Fin n → Fin n) (hσ : Function.Injective σ)
    (x : ι) : (∃ j, (reorder e σ hσ).site j = x) ↔ ∃ j, e.site j = x := by
  have hsurj : Function.Surjective σ := Finite.surjective_of_injective hσ
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨σ j, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨j', rfl⟩ := hsurj j
    exact ⟨j', rfl⟩

/-- The image of a span of rows of codes. -/
theorem image_spanV [Fintype ι] {n : ℕ} (e : Embed n ι) (rows : List (List ℕ)) :
    e.image (spanV n rows) =
      Submodule.span Letter ((fun r => e.toLin (vec n r)) '' {r | r ∈ rows}) := by
  rw [Embed.image, spanV, Submodule.map_span, Set.image_image]

theorem image_spanV_le [Fintype ι] {n : ℕ} (e : Embed n ι) (rows : List (List ℕ))
    {C : Submodule Letter (ι → Letter)} (h : ∀ r ∈ rows, e.toLin (vec n r) ∈ C) :
    e.image (spanV n rows) ≤ C := by
  rw [image_spanV, Submodule.span_le]
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

theorem toLin_mem_image_spanV [Fintype ι] {n : ℕ} (e : Embed n ι) {rows : List (List ℕ)}
    {r : List ℕ} (hr : r ∈ rows) : e.toLin (vec n r) ∈ e.image (spanV n rows) := by
  rw [image_spanV]
  exact Submodule.subset_span ⟨r, hr, rfl⟩

theorem vec_mem_spanV {n : ℕ} {rows : List (List ℕ)} {r : List ℕ} (hr : r ∈ rows) :
    vec n r ∈ spanV n rows :=
  Submodule.subset_span ⟨r, hr, rfl⟩

/-! ## Combinations and the Hermitian form on codes -/

theorem L4_foldl_lin (j : ℕ) (l : List (ℕ × List ℕ)) (hl : ∀ q ∈ l, q.1 < 4 ∧ ∀ a ∈ q.2, a < 4)
    (s : ℕ) :
    L4 (l.foldl (fun acc q => acc ^^^ mul4 q.1 (q.2.getD j 0)) s) =
      L4 s + (l.map fun q => L4 q.1 * L4 (q.2.getD j 0)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons q l ih =>
    rw [List.foldl_cons, ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))]
    have hq := hl q List.mem_cons_self
    have hj : q.2.getD j 0 < 4 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : q.2[j]? with
      | none => simp
      | some b => exact hq.2 b (List.mem_of_getElem? h)
    rw [L4_xor, L4_mul hq.1 hj, List.map_cons, List.sum_cons]
    ring

/-- A combination of rows of codes lies in their span. -/
theorem lin_mem_spanV (n : ℕ) (cs : List ℕ) (rows : List (List ℕ)) (hc : ∀ c ∈ cs, c < 4)
    (hr : ∀ r ∈ rows, ∀ a ∈ r, a < 4) :
    vec n ((List.range n).map fun j =>
      (cs.zip rows).foldl (fun acc q => acc ^^^ mul4 q.1 (q.2.getD j 0)) 0) ∈ spanV n rows := by
  have hl : ∀ q ∈ cs.zip rows, q.1 < 4 ∧ ∀ a ∈ q.2, a < 4 := fun q hq =>
    ⟨hc _ (List.of_mem_zip hq).1, hr _ (List.of_mem_zip hq).2⟩
  have heq : vec n ((List.range n).map fun j =>
      (cs.zip rows).foldl (fun acc q => acc ^^^ mul4 q.1 (q.2.getD j 0)) 0) =
      ((cs.zip rows).map fun q => L4 q.1 • vec n q.2).sum := by
    funext j
    rw [Pi.list_sum_apply, List.map_map]
    simp only [vec]
    rw [getD_eq_getElem' _ _ (by simp), List.getElem_map, List.getElem_range,
      L4_foldl_lin _ _ hl, L4_zero, zero_add]
    rfl
  rw [heq]
  refine list_sum_mem (fun x hx => ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact Submodule.smul_mem _ _ (vec_mem_spanV (List.of_mem_zip hq).2)

theorem foldl_xor_lt (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < 4 ∧ p.2 < 4) (s : ℕ) (hs : s < 4) :
    l.foldl (fun s p => s ^^^ mul4 (mul4 p.1 p.1) p.2) s < 4 := by
  induction l generalizing s with
  | nil => exact hs
  | cons p l ih =>
    rw [List.foldl_cons]
    apply ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have hp := hl p List.mem_cons_self
    have h1 := mul4_lt (mul4_lt hp.1 hp.1) hp.2
    exact Nat.xor_lt_two_pow (n := 2) hs h1

theorem inner4_lt (x y : List ℕ) (hx : ∀ a ∈ x, a < 4) (hy : ∀ a ∈ y, a < 4) : inner4 x y < 4 :=
  foldl_xor_lt _ (fun p hp => ⟨hx _ (List.of_mem_zip hp).1, hy _ (List.of_mem_zip hp).2⟩) 0
    (by norm_num)

/-- Two rows whose words are orthogonal have `inner4 = 0`. -/
theorem inner4_eq_zero (n : ℕ) (x y : List ℕ) (hx : x.length = n) (hy : y.length = n)
    (hx4 : ∀ a ∈ x, a < 4) (hy4 : ∀ a ∈ y, a < 4) (h : inner (vec n x) (vec n y) = 0) :
    inner4 x y = 0 := by
  have h1 := L4_inner4 n x y hx hy hx4 hy4
  rw [h] at h1
  have h2 := (L4_eq_zero _).mp h1
  rwa [Nat.mod_eq_of_lt (inner4_lt x y hx4 hy4)] at h2

end TreeAux

end Bound27
