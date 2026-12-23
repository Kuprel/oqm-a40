import Bound27.Link

/-!
# Coset decomposition

The sites are split into parts. Part `p` carries a subcode `sub` of `D`
supported on its sites, a grouping of its sites, and the promise that the
local weight profile of every coset `v + sub` (`v ∈ D`) is one of the types
of the system's part. Translating by the sum of the subcodes then writes the
split weight enumerator of `D`, times the size of that sum, as a
nonnegative combination of columns: the weight of a column is the number of
words of `D` whose cosets have its types.
-/

namespace Bound27
open Theory.HermitianCode Check

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weights of `x` on the groups `0, …, n-1` of a part. -/
def localProfile (sites : Finset ι) (grp : ι → ℕ) (n : ℕ) (x : ι → Letter) : List ℕ :=
  (List.range n).map fun i => wtOn (sites.filter (grp · = i)) x

/-- The number of words of `x + U` with local profile `w`. -/
noncomputable def localCount (U : Submodule Letter (ι → Letter)) (sites : Finset ι)
    (grp : ι → ℕ) (n : ℕ) (x : ι → Letter) (w : List ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : ι → Letter => u ∈ U ∧ localProfile sites grp n (x + u) = w).card

/-- A part of the sites realizing the part `p` of a system inside `D`. -/
structure LocalPart (D : Code ι) (p : Part) where
  sites : Finset ι
  sub : Submodule Letter (ι → Letter)
  grp : ι → ℕ
  sub_le : sub ≤ D
  supp : ∀ x ∈ sub, ∀ i ∉ sites, x i = 0
  grp_lt : ∀ i ∈ sites, grp i < p.dims.length
  sizes : ∀ k < p.dims.length, (sites.filter (grp · = k)).card = p.dims.getD k 0
  covers : ∀ v ∈ D, ∃ t < ntypes p, ∀ w : List ℕ, w.length = p.dims.length →
    localCount sub sites grp p.dims.length v w = partCnt p w t

/-- A marking of `D` by the parts of `s`: the parts' sites partition the sites,
and the root is in group 0 of part 0. -/
structure Marking (D : Code ι) (s : Sys) (root : ι) where
  parts : List (Σ p : Part, LocalPart D p)
  fst : parts.map Sigma.fst = s.parts
  disjoint : parts.Pairwise fun a b => Disjoint a.2.sites b.2.sites
  cover : ∀ i, ∃ a ∈ parts, i ∈ a.2.sites
  root_mem : ∃ h : 0 < parts.length, root ∈ (parts.get ⟨0, h⟩).2.sites ∧
    (parts.get ⟨0, h⟩).2.grp root = 0

variable {D : Code ι} {s : Sys} {root : ι}

/-- The sum of the subcodes of the parts. -/
def Marking.sub (M : Marking D s root) : Submodule Letter (ι → Letter) :=
  (M.parts.map fun a => a.2.sub).foldr (· ⊔ ·) ⊥

/-- The type of `v`'s coset in part `a` (the first type that fits; `0` off `D`). -/
noncomputable def typeOf {p : Part} (P : LocalPart D p) (v : ι → Letter) : ℕ := by
  classical
  exact if h : v ∈ D then Nat.find (P.covers v h) else 0

/-- The column of `v`'s coset: `∑_p t_p S_p`. -/
noncomputable def colOfAux : List (Σ p : Part, LocalPart D p) → (ι → Letter) → ℕ
  | [], _ => 0
  | a :: as, v => typeOf a.2 v + ntypes a.1 * colOfAux as v

noncomputable def Marking.colOf (M : Marking D s root) (v : ι → Letter) : ℕ :=
  colOfAux M.parts v

/-- The weight of a column: the number of words of `D` in cosets of that column. -/
noncomputable def Marking.weight (M : Marking D s root) (c : ℕ) : ℤ := by
  classical
  exact ((Finset.univ.filter fun v : ι → Letter => v ∈ D ∧ M.colOf v = c).card : ℤ)


/-! ## Auxiliary lemmas for the coset decomposition -/

namespace DecompAux

/-- The concatenated group sizes of a list of parts. -/
def fd (L : List (Σ p : Part, LocalPart D p)) : List ℕ := (L.map fun a => a.1.dims).flatten

/-- The sum of the subcodes of a list of parts. -/
def subL (L : List (Σ p : Part, LocalPart D p)) : Submodule Letter (ι → Letter) :=
  (L.map fun a => a.2.sub).foldr (· ⊔ ·) ⊥

/-- The flat group of a site: offset of the first part containing it plus its local group. -/
def gAux : List (Σ p : Part, LocalPart D p) → ℕ → ι → ℕ
  | [], o, _ => o
  | a :: L, o, i => if i ∈ a.2.sites then o + a.2.grp i else gAux L (o + a.1.dims.length) i

/-- The local profiles of `x`, part by part, are the consecutive slices of `wl`. -/
def lcond : List (Σ p : Part, LocalPart D p) → (ι → Letter) → List ℕ → Prop
  | [], _, wl => wl = []
  | a :: L, x, wl => localProfile a.2.sites a.2.grp a.1.dims.length x = wl.take a.1.dims.length ∧
      lcond L x (wl.drop a.1.dims.length)

@[simp] lemma fd_nil : fd ([] : List (Σ p : Part, LocalPart D p)) = [] := rfl
@[simp] lemma fd_cons (a : Σ p : Part, LocalPart D p) (L) : fd (a :: L) = a.1.dims ++ fd L := by
  simp [fd]
@[simp] lemma subL_nil : subL ([] : List (Σ p : Part, LocalPart D p)) = ⊥ := rfl
@[simp] lemma subL_cons (a : Σ p : Part, LocalPart D p) (L) :
    subL (a :: L) = a.2.sub ⊔ subL L := rfl

lemma gAux_ge (L : List (Σ p : Part, LocalPart D p)) (o : ℕ) (i : ι) : o ≤ gAux L o i := by
  induction L generalizing o with
  | nil => simp [gAux]
  | cons a L ih =>
    simp only [gAux]
    split_ifs
    · omega
    · exact le_trans (by omega) (ih _)

lemma gAux_out (L : List (Σ p : Part, LocalPart D p)) (o : ℕ) (i : ι)
    (h : ∀ a ∈ L, i ∉ a.2.sites) : gAux L o i = o + (fd L).length := by
  induction L generalizing o with
  | nil => simp [gAux]
  | cons a L ih =>
    simp only [gAux, if_neg (h a List.mem_cons_self)]
    rw [ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp only [fd_cons, List.length_append]
    omega

lemma gAux_lt (L : List (Σ p : Part, LocalPart D p)) (o : ℕ) (i : ι)
    (h : ∃ a ∈ L, i ∈ a.2.sites) : gAux L o i < o + (fd L).length := by
  induction L generalizing o with
  | nil => simp at h
  | cons a L ih =>
    simp only [gAux, fd_cons, List.length_append]
    split_ifs with hi
    · have := a.2.grp_lt i hi
      omega
    · obtain ⟨b, hb, hib⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hib hi
      · have := ih (o + a.1.dims.length) ⟨b, hb, hib⟩
        omega

lemma gAux_root (L : List (Σ p : Part, LocalPart D p)) {root : ι} (h0 : 0 < L.length)
    (hr : root ∈ (L.get ⟨0, h0⟩).2.sites) (hg : (L.get ⟨0, h0⟩).2.grp root = 0) :
    gAux L 0 root = 0 := by
  cases L with
  | nil => simp at h0
  | cons a L =>
    simp only [List.get_eq_getElem, List.getElem_cons_zero] at hr hg
    simp [gAux, hr, hg]

lemma filter_gAux_head (a : Σ p : Part, LocalPart D p) (L : List (Σ p : Part, LocalPart D p))
    (o k : ℕ) (hk : k < a.1.dims.length) :
    Finset.univ.filter (fun i => gAux (a :: L) o i = o + k) =
      a.2.sites.filter (fun i => a.2.grp i = k) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [gAux]
  split_ifs with hi
  · simp [hi]
  · simp only [hi, false_and, iff_false]
    have := gAux_ge L (o + a.1.dims.length) i
    omega

lemma filter_gAux_tail (a : Σ p : Part, LocalPart D p) (L : List (Σ p : Part, LocalPart D p))
    (o k : ℕ) (hk : k < (fd L).length) (hd : ∀ b ∈ L, Disjoint a.2.sites b.2.sites) :
    Finset.univ.filter (fun i => gAux (a :: L) o i = o + (a.1.dims.length + k)) =
      Finset.univ.filter (fun i => gAux L (o + a.1.dims.length) i = o + a.1.dims.length + k) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [gAux]
  split_ifs with hi
  · have h1 := a.2.grp_lt i hi
    have h2 : ∀ b ∈ L, i ∉ b.2.sites := fun b hb hib =>
      Finset.disjoint_left.mp (hd b hb) hi hib
    rw [gAux_out L _ i h2]
    omega
  · omega

lemma forall_lt_add {P : ℕ → Prop} {n m : ℕ} :
    (∀ k < n + m, P k) ↔ (∀ k < n, P k) ∧ (∀ k < m, P (n + k)) := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega), fun k hk => h (n + k) (by omega)⟩
  · rintro ⟨h1, h2⟩ k hk
    by_cases hkn : k < n
    · exact h1 k hkn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hkn)
      exact h2 j (by omega)

lemma card_filter_gAux (L : List (Σ p : Part, LocalPart D p))
    (hL : L.Pairwise fun a b => Disjoint a.2.sites b.2.sites) (o k : ℕ)
    (hk : k < (fd L).length) :
    (Finset.univ.filter (fun i => gAux L o i = o + k)).card = (fd L).getD k 0 := by
  induction L generalizing o k with
  | nil => simp at hk
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    simp only [fd_cons, List.length_append] at hk ⊢
    by_cases hka : k < a.1.dims.length
    · rw [filter_gAux_head a L o k hka, a.2.sizes k hka]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hka]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hka)
      rw [filter_gAux_tail a L o j (by omega) hL.1, ih hL.2 _ j (by omega)]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : a.1.dims.length ≤ a.1.dims.length + j),
        Nat.add_sub_cancel_left]

omit [Fintype ι] [DecidableEq ι] in
lemma localProfile_eq_iff (sites : Finset ι) (grp : ι → ℕ) (n : ℕ) (x : ι → Letter)
    (l : List ℕ) (hl : l.length = n) :
    localProfile sites grp n x = l ↔
      ∀ k < n, wtOn (sites.filter (grp · = k)) x = l.getD k 0 := by
  unfold localProfile
  constructor
  · rintro rfl k hk
    simp [List.getD_eq_getElem?_getD, hk]
  · intro h
    apply List.ext_getElem (by simp [hl])
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [h k (by simpa using h1)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

lemma lcond_iff (L : List (Σ p : Part, LocalPart D p))
    (hL : L.Pairwise fun a b => Disjoint a.2.sites b.2.sites) (o : ℕ) (x : ι → Letter)
    (wl : List ℕ) (hwl : wl.length = (fd L).length) :
    (∀ k < (fd L).length,
      wtOn (Finset.univ.filter (fun i => gAux L o i = o + k)) x = wl.getD k 0) ↔
      lcond L x wl := by
  induction L generalizing o wl with
  | nil =>
    simp only [fd_nil, List.length_nil] at hwl ⊢
    simp [lcond, List.length_eq_zero_iff.mp hwl]
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    simp only [fd_cons, List.length_append] at hwl ⊢
    rw [forall_lt_add]
    simp only [lcond]
    have hlen : (wl.drop a.1.dims.length).length = (fd L).length := by simp; omega
    rw [← ih hL.2 (o + a.1.dims.length) _ hlen,
      localProfile_eq_iff _ _ _ _ _ (by simp; omega)]
    apply and_congr
    · apply forall₂_congr
      intro k hk
      rw [filter_gAux_head a L o k hk]
      simp [List.getD_eq_getElem?_getD, hk]
    · apply forall₂_congr
      intro k hk
      rw [filter_gAux_tail a L o k hk hL.1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [Fintype ι] [DecidableEq ι] in
lemma localProfile_congr (sites : Finset ι) (grp : ι → ℕ) (n : ℕ) {x y : ι → Letter}
    (h : ∀ i ∈ sites, x i = y i) :
    localProfile sites grp n x = localProfile sites grp n y := by
  unfold localProfile wtOn
  refine List.map_congr_left fun k _ => ?_
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [h i (Finset.mem_filter.mp hi).1]

lemma lcond_congr (L : List (Σ p : Part, LocalPart D p)) {x y : ι → Letter}
    (h : ∀ b ∈ L, ∀ i ∈ b.2.sites, x i = y i) (wl : List ℕ) :
    lcond L x wl ↔ lcond L y wl := by
  induction L generalizing wl with
  | nil => rfl
  | cons a L ih =>
    simp only [lcond]
    rw [localProfile_congr _ _ _ (h a List.mem_cons_self),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

lemma subL_supp (L : List (Σ p : Part, LocalPart D p)) {y : ι → Letter} (hy : y ∈ subL L)
    (i : ι) (hi : ∀ b ∈ L, i ∉ b.2.sites) : y i = 0 := by
  induction L generalizing y with
  | nil =>
    rw [subL_nil, Submodule.mem_bot] at hy
    simp [hy]
  | cons a L ih =>
    rw [subL_cons, Submodule.mem_sup] at hy
    obtain ⟨y1, h1, y2, h2, rfl⟩ := hy
    rw [Pi.add_apply, a.2.supp y1 h1 i (hi a List.mem_cons_self),
      ih h2 (fun b hb => hi b (List.mem_cons_of_mem _ hb)), add_zero]

lemma subL_le (L : List (Σ p : Part, LocalPart D p)) : subL L ≤ D := by
  induction L with
  | nil => exact bot_le
  | cons a L ih => exact sup_le a.2.sub_le ih

lemma typeOf_spec {p : Part} (P : LocalPart D p) {v : ι → Letter} (hv : v ∈ D) :
    typeOf P v < ntypes p ∧ ∀ w : List ℕ, w.length = p.dims.length →
      localCount P.sub P.sites P.grp p.dims.length v w = partCnt p w (typeOf P v) := by
  classical
  unfold typeOf
  rw [dif_pos hv]
  convert Nat.find_spec (P.covers v hv)

lemma digits_colOfAux (L : List (Σ p : Part, LocalPart D p)) (v : ι → Letter)
    (h : ∀ a ∈ L, typeOf a.2 v < ntypes a.1) :
    digits (L.map Sigma.fst) (colOfAux L v) = L.map fun a => typeOf a.2 v := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := h a List.mem_cons_self
    have hpos : 0 < ntypes a.1 := by omega
    simp only [List.map_cons, colOfAux, digits]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt ha, zero_add, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

lemma count_eq (L : List (Σ p : Part, LocalPart D p))
    (hL : L.Pairwise fun a b => Disjoint a.2.sites b.2.sites)
    (v : ι → Letter) (hv : v ∈ D) (wl : List ℕ) (hwl : wl.length = (fd L).length) :
    (by classical exact
      (Finset.univ.filter fun u => u ∈ subL L ∧ lcond L (v + u) wl).card) =
      partsCount (L.map Sigma.fst) wl (L.map fun a => typeOf a.2 v) := by
  classical
  induction L generalizing wl with
  | nil =>
    simp only [fd_nil, List.length_nil, List.length_eq_zero_iff] at hwl
    subst hwl
    simp only [subL_nil, Submodule.mem_bot, lcond, and_true, List.map_nil, partsCount, if_true]
    convert Finset.card_singleton (0 : ι → Letter)
    ext u
    simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    simp only [fd_cons, List.length_append] at hwl
    have hd : ∀ b ∈ L, Disjoint a.2.sites b.2.sites := hL.1
    let A := Finset.univ.filter fun x : ι → Letter =>
      x ∈ a.2.sub ∧ localProfile a.2.sites a.2.grp a.1.dims.length (v + x) = wl.take a.1.dims.length
    let B := Finset.univ.filter fun y : ι → Letter =>
      y ∈ subL L ∧ lcond L (v + y) (wl.drop a.1.dims.length)
    have hy0 : ∀ y ∈ subL L, ∀ i ∈ a.2.sites, y i = 0 := fun y hy i hi =>
      subL_supp L hy i (fun b hb hib => Finset.disjoint_left.mp (hd b hb) hi hib)
    have hx0 : ∀ x ∈ a.2.sub, ∀ b ∈ L, ∀ i ∈ b.2.sites, x i = 0 := fun x hx b hb i hib =>
      a.2.supp x hx i (fun hi => Finset.disjoint_left.mp (hd b hb) hi hib)
    have hset : (Finset.univ.filter fun u => u ∈ subL (a :: L) ∧ lcond (a :: L) (v + u) wl) =
        (A ×ˢ B).image fun q => q.1 + q.2 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, A, B, Prod.exists]
      simp only [subL_cons, lcond]
      constructor
      · rintro ⟨hu, h1, h2⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hu
        refine ⟨x, y, ⟨⟨hx, ?_⟩, hy, ?_⟩, rfl⟩
        · rw [← h1]
          apply localProfile_congr
          intro i hi
          simp [hy0 y hy i hi]
        · rw [lcond_congr L (y := v + (x + y))]
          · exact h2
          · intro b hb i hi
            simp [hx0 x hx b hb i hi]
      · rintro ⟨x, y, ⟨⟨hx, h1⟩, hy, h2⟩, rfl⟩
        refine ⟨Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩, ?_, ?_⟩
        · rw [← h1]
          apply localProfile_congr
          intro i hi
          simp [hy0 y hy i hi]
        · rw [lcond_congr L (y := v + y)]
          · exact h2
          · intro b hb i hi
            simp [hx0 x hx b hb i hi]
    have hinj : Set.InjOn (fun q : (ι → Letter) × (ι → Letter) => q.1 + q.2) ↑(A ×ˢ B) := by
      rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, A, B,
        Finset.mem_univ, true_and] at hxy hxy'
      simp only at heq
      have key : ∀ i, x i = x' i ∧ y i = y' i := by
        intro i
        have hi := congrFun heq i
        simp only [Pi.add_apply] at hi
        by_cases hia : i ∈ a.2.sites
        · have h1 := hy0 y hxy.2.1 i hia
          have h2 := hy0 y' hxy'.2.1 i hia
          rw [h1, h2, add_zero, add_zero] at hi
          exact ⟨hi, h1.trans h2.symm⟩
        · have h1 : x i = 0 := a.2.supp x hxy.1.1 i hia
          have h2 : x' i = 0 := a.2.supp x' hxy'.1.1 i hia
          rw [h1, h2, zero_add, zero_add] at hi
          exact ⟨h1.trans h2.symm, hi⟩
      exact Prod.ext (funext fun i => (key i).1) (funext fun i => (key i).2)
    have hA : A.card = partCnt a.1 (wl.take a.1.dims.length) (typeOf a.2 v) := by
      rw [← (typeOf_spec a.2 hv).2 _ (by simp; omega)]
      unfold localCount
      convert rfl
    have hB : B.card =
        partsCount (L.map Sigma.fst) (wl.drop a.1.dims.length) (L.map fun a => typeOf a.2 v) := by
      rw [← ih hL.2 _ (by simp; omega)]
    convert_to ((A ×ˢ B).image fun q => q.1 + q.2).card = _
    · rw [← hset]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, hA, hB]
    rfl

lemma increasing_pairwise : ∀ l : List ℕ, increasing l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := increasing_pairwise (b :: t) h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

lemma cols_nodup {s : Sys} (hs : sysOK s = true) : s.cols.Nodup := by
  have : increasing s.cols = true := by
    simp only [sysOK, Bool.and_eq_true] at hs
    exact hs.1.1.2
  exact (increasing_pairwise _ this).imp ne_of_lt

end DecompAux

/-- **Coset decomposition.** If every word's column is kept, the marking
realizes the system, with some grouping `g` and scale the size of the sum of
the subcodes. -/
theorem Marking.realizes [Fintype D] (M : Marking D s root) (hD : SelfDual D)
    (hN : s.N = Fintype.card ι) (hs : sysOK s = true)
    (hcol : ∀ v ∈ D, M.colOf v ∈ s.cols) :
    ∃ (g : ι → Fin (flatDims s).length) (scale : ℕ), 0 < scale ∧
      Realizes D s g root scale M.weight := by
  classical
  have hfd : DecompAux.fd M.parts = flatDims s := by
    rw [flatDims, ← M.fst, List.map_map]
    rfl
  have hlt : ∀ i, DecompAux.gAux M.parts 0 i < (flatDims s).length := fun i => by
    have := DecompAux.gAux_lt M.parts 0 i (M.cover i)
    rwa [hfd, zero_add] at this
  let g : ι → Fin (flatDims s).length := fun i => ⟨DecompAux.gAux M.parts 0 i, hlt i⟩
  have hgroup : ∀ k : Fin (flatDims s).length,
      group g k = Finset.univ.filter (fun i => DecompAux.gAux M.parts 0 i = 0 + k.val) := by
    intro k
    ext i
    simp [group, g, Fin.ext_iff]
  have hprof : ∀ (x : ι → Letter) (w : Fin (flatDims s).length → ℕ),
      profile g x = w ↔ DecompAux.lcond M.parts x (List.ofFn w) := by
    intro x w
    rw [← DecompAux.lcond_iff M.parts M.disjoint 0 x (List.ofFn w) (by simp [hfd]), funext_iff]
    constructor
    · intro h k hk
      rw [hfd] at hk
      have := h ⟨k, hk⟩
      simp only [profile, hgroup] at this
      rw [this]
      simp [List.getD_eq_getElem?_getD, hk]
    · intro h k
      have := h k.val (by rw [hfd]; exact k.2)
      simp only [profile, hgroup]
      rw [this]
      simp [List.getD_eq_getElem?_getD]
  let S := Finset.univ.filter fun u : ι → Letter => u ∈ M.sub
  refine ⟨g, S.card, Finset.card_pos.mpr ⟨0, by simp [S]⟩, ?_⟩
  refine
    { selfDual := hD
      length := rfl
      sizes := ?_
      root := ?_
      card := hN
      nonneg := ?_
      decomp := ?_ }
  · intro k
    rw [hgroup, DecompAux.card_filter_gAux M.parts M.disjoint 0 k.val (by rw [hfd]; exact k.2), hfd]
  · obtain ⟨h0, hr, hg⟩ := M.root_mem
    exact DecompAux.gAux_root M.parts h0 hr hg
  · intro c _
    unfold Marking.weight
    exact Int.natCast_nonneg _
  · intro w
    let Dset := Finset.univ.filter fun v : ι → Letter => v ∈ D
    have hsplit : splitCount D g w = (Dset.filter fun x => profile g x = w).card := by
      unfold splitCount
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext x
      simp [Dset, Finset.mem_map]
      exact and_comm
    have htr : ∀ u ∈ S, (Dset.filter fun v => profile g (v + u) = w).card =
        (Dset.filter fun x => profile g x = w).card := by
      intro u hu
      have hu' : u ∈ M.sub := by simpa [S] using hu
      have huD : u ∈ D := DecompAux.subL_le M.parts hu'
      apply Finset.card_nbij' (· + u) (· - u)
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter] at hv ⊢
        simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨D.add_mem hv.1 huD, hv.2⟩
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨D.sub_mem hx.1 huD, by simpa using hx.2⟩
      · intro v _
        simp
      · intro x _
        simp
    have hdc : S.card * (Dset.filter fun x => profile g x = w).card =
        ∑ v ∈ Dset, (S.filter fun u => profile g (v + u) = w).card := by
      calc S.card * (Dset.filter fun x => profile g x = w).card
          = ∑ u ∈ S, (Dset.filter fun v => profile g (v + u) = w).card := by
            rw [Finset.sum_congr rfl htr, Finset.sum_const, smul_eq_mul]
        _ = ∑ v ∈ Dset, (S.filter fun u => profile g (v + u) = w).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
    have hcnt : ∀ v ∈ Dset, (S.filter fun u => profile g (v + u) = w).card =
        partsCount s.parts (List.ofFn w) (digits s.parts (M.colOf v)) := by
      intro v hv
      have hvD : v ∈ D := by simpa [Dset] using hv
      have e1 : (S.filter fun u => profile g (v + u) = w) =
          Finset.univ.filter fun u =>
            u ∈ DecompAux.subL M.parts ∧ DecompAux.lcond M.parts (v + u) (List.ofFn w) := by
        ext u
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hprof]
        rfl
      rw [e1]
      refine ((DecompAux.count_eq M.parts M.disjoint v hvD _ (by simp [hfd])).trans ?_)
      rw [Marking.colOf, ← M.fst,
        DecompAux.digits_colOfAux M.parts v (fun a _ => (DecompAux.typeOf_spec a.2 hvD).1)]
    have hfib : ∑ v ∈ Dset, partsCount s.parts (List.ofFn w) (digits s.parts (M.colOf v)) =
        (s.cols.map fun c => (Finset.univ.filter fun v : ι → Letter => v ∈ D ∧ M.colOf v = c).card *
          partsCount s.parts (List.ofFn w) (digits s.parts c)).sum := by
      rw [← List.sum_toFinset _ (DecompAux.cols_nodup hs),
        ← Finset.sum_fiberwise_of_maps_to' (s := Dset) (g := M.colOf) (t := s.cols.toFinset)
          (f := fun c => partsCount s.parts (List.ofFn w) (digits s.parts c))
          (fun v hv => List.mem_toFinset.mpr (hcol v (by simpa [Dset] using hv)))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_const, smul_eq_mul, Finset.filter_filter]
    have hnat := hdc.trans ((Finset.sum_congr rfl hcnt).trans hfib)
    rw [hsplit]
    unfold Marking.weight
    rw [← Nat.cast_mul, hnat, Nat.cast_list_sum, List.map_map]
    congr 1

end Bound27
