import Bound27.DesignCheck
import Bound27.Decomp
import Bound27.Standard
import Bound27.DesignAux2
import Bound27.DesignAux3

/-!
# A checked design is a local part

A design (group sizes, rows, coset representatives, pivots) whose shape and
coset profiles pass `DesignCheck`, embedded in `D` by an `Embed` whose image
of the row span lies in `D`, gives a `LocalPart D p`: every word of `D` meets
the design's sites in a coset of the row span whose profile is a type of `p`.

Why: the rows are isotropic and the representatives orthogonal to them; the
triangular form makes `rows ++ reps` independent, so they span the whole
orthogonal space (`n - k` dimensions). A word of `D`, pulled back to the
standard sites, is orthogonal to the rows, so it is a combination of the
representatives plus a word of the span, and its coset's profile is the
histogram that `repOK` compares.
-/

namespace Bound27
open Theory.HermitianCode Check Design

/-- A letter from its code `0, 1, ω, ω²`. -/
def codeLetter (a : ℕ) : Letter := ofNat4 ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The span of a design's rows on its standard sites. -/
noncomputable def Design.Data.code (dd : Data) : Code (Fin (sumN dd.dims)) :=
  Submodule.span Letter (Set.range fun (r : Fin dd.rows.length) (j : Fin (sumN dd.dims)) =>
    codeLetter ((dd.rows.get r).getD j 0))

/-- The group of standard site `j`: groups are consecutive with sizes `dims`. -/
def groupOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: ds, j => if j < d then 0 else groupOf ds (j - d) + 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-- The group of a site of `ι` under an embedding of the standard sites. -/
noncomputable def embGrp {n : ℕ} (e : Embed n ι) (dims : List ℕ) (i : ι) : ℕ := by
  classical
  exact if h : ∃ j, e.site j = i then groupOf dims (Classical.choose h).val else 0

/-- Checking the representatives in consecutive chunks covers them all. -/
theorem repsOK_chunks (dd : Data) (p : Part) (c s : ℕ)
    (h : ∀ i < c, repsOK dd p (i * s) ((i + 1) * s) = true)
    (hc : 4 ^ dd.reps.length ≤ c * s) : repsOK dd p 0 (4 ^ dd.reps.length) = true := by
  have hpos : 0 < 4 ^ dd.reps.length := by positivity
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, mul_zero] at hc; omega
    · exact h0
  unfold repsOK at h ⊢
  rw [List.all_eq_true]
  intro x hx
  rw [List.drop_zero, Nat.sub_zero, List.mem_iff_getElem] at hx
  obtain ⟨m, hm, rfl⟩ := hx
  rw [List.length_take] at hm
  have hmL : m < (combos dd.reps).length := by omega
  have hm4 : m < 4 ^ dd.reps.length := by omega
  rw [List.getElem_take]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < s ∧ m = q * s + r :=
    ⟨m / s, m % s, Nat.mod_lt m hs, by rw [mul_comm]; exact (Nat.div_add_mod m s).symm⟩
  have hi : q < c := by
    by_contra hcon
    have : c * s ≤ q * s := Nat.mul_le_mul_right s (not_lt.mp hcon)
    omega
  have hq1 : (q + 1) * s = q * s + s := by ring
  have hall := h q hi
  rw [List.all_eq_true] at hall
  apply hall
  rw [List.mem_iff_getElem]
  refine ⟨r, ?_, ?_⟩
  · rw [List.length_take, List.length_drop, hq1]
    omega
  · rw [List.getElem_take, List.getElem_drop]

/-! ## Proof of `designLocal` -/

namespace DesignProof
open DesignAux Finset

lemma code_eq_spanV (dd : Data) : dd.code = spanV (sumN dd.dims) dd.rows := by
  unfold Design.Data.code spanV
  rw [← range_get_eq]
  rfl

/-! ### Groups -/

lemma groupOf_lt (ds : List ℕ) (j : ℕ) (h : j < sumN ds) : groupOf ds j < ds.length := by
  induction ds generalizing j with
  | nil => simp [sumN] at h
  | cons d ds ih =>
    simp only [groupOf, List.length_cons]
    split_ifs with hj
    · omega
    · have := ih (j - d) (by simp only [sumN] at h; omega)
      omega

lemma FP_eq_map (ds : List ℕ) (off : ℕ) (S : Finset ℕ) :
    FP ds off S = (List.range ds.length).map (fun g =>
      (S.filter fun j => off ≤ j ∧ groupOf ds (j - off) = g ∧ j < off + sumN ds).card) := by
  induction ds generalizing off with
  | nil => rfl
  | cons d ds ih =>
    rw [FP, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · congr 1
      apply Finset.filter_congr
      intro j _
      simp only [groupOf, sumN]
      by_cases h : j - off < d
      · simp only [h, if_true, true_and]
        constructor <;> intro hh <;> omega
      · simp only [h, if_false]
        constructor <;> intro hh <;> omega
    · apply List.map_congr_left
      intro g _
      simp only [Function.comp_apply]
      congr 1
      apply Finset.filter_congr
      intro j _
      simp only [groupOf, sumN]
      by_cases h : j - off < d
      · simp only [h, if_true]
        constructor <;> intro hh <;> omega
      · simp only [h, if_false, Nat.sub_sub]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨by omega, by omega, by omega⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨by omega, by omega, by omega⟩

lemma FP_full (ds : List ℕ) (off : ℕ) (S : Finset ℕ)
    (hS : ∀ j, off ≤ j → j < off + sumN ds → j ∈ S) : FP ds off S = ds := by
  induction ds generalizing off with
  | nil => rfl
  | cons d ds ih =>
    rw [FP, ih (off + d) (fun j h1 h2 => hS j (by omega) (by simp only [sumN]; omega))]
    congr 1
    rw [show (S.filter fun j => off ≤ j ∧ j < off + d) = Finset.Ico off (off + d) from ?_]
    · simp
    · ext j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨hS j h.1 (by simp only [sumN]; omega), h⟩

lemma card_group (ds : List ℕ) (g : ℕ) (hg : g < ds.length) :
    ((range (sumN ds)).filter fun j => groupOf ds j = g).card = ds.getD g 0 := by
  have h1 := FP_full ds 0 (range (sumN ds)) (fun j _ h => by simpa using h)
  rw [FP_eq_map] at h1
  have h2 := congrArg (fun l => l.getD g 0) h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg,
    Option.map_some, Option.getD_some] at h2
  rw [List.getD_eq_getElem?_getD, ← h2]
  congr 1
  apply Finset.filter_congr
  intro j hj
  simp only [Finset.mem_range] at hj
  simp [hj]

lemma card_fin_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin n => P j.val).card = ((range n).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.isLt, ha⟩
  · rintro ⟨hj, h⟩
    exact ⟨⟨j, hj⟩, h, rfl⟩

omit [Fintype ι] in
lemma embGrp_site' {n : ℕ} (e : Embed n ι) (dims : List ℕ) (j : Fin n) :
    embGrp e dims (e.site j) = groupOf dims j.val := by
  have h : ∃ j', e.site j' = e.site j := ⟨j, rfl⟩
  unfold embGrp
  rw [dif_pos h]
  congr 2
  exact e.inj (Classical.choose_spec h)

/-! ### The embedding -/

omit [Fintype ι] in
lemma toLin_site {n : ℕ} (e : Embed n ι) (x : Fin n → Letter) (j : Fin n) :
    e.toLin x (e.site j) = e.scale j * x j := by
  change (∑ i, if e.site i = e.site j then e.scale i * x i else 0) = _
  simp only [e.inj.eq_iff]
  rw [Finset.sum_ite_eq']
  simp

omit [Fintype ι] in
lemma toLin_off {n : ℕ} (e : Embed n ι) (x : Fin n → Letter) (i : ι)
    (h : ∀ j, e.site j ≠ i) : e.toLin x i = 0 := by
  change (∑ j, if e.site j = i then e.scale j * x j else 0) = 0
  exact Finset.sum_eq_zero fun j _ => if_neg (h j)

omit [Fintype ι] in
lemma toLin_inj {n : ℕ} (e : Embed n ι) : Function.Injective e.toLin := by
  intro x y hxy
  funext j
  have := congrFun hxy (e.site j)
  rw [toLin_site, toLin_site] at this
  exact mul_left_cancel₀ (e.scale_ne j) this

lemma inner_toLin {n : ℕ} (e : Embed n ι) (u : Fin n → Letter) (v : ι → Letter) :
    inner (e.toLin u) v = inner u (fun j => e.scale j ^ 2 * v (e.site j)) := by
  unfold Theory.HermitianCode.inner
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e.site))]
  · rw [Finset.sum_image (fun a _ b _ h => e.inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toLin_site]
    ring
  · intro i _ hi
    have : ∀ j, e.site j ≠ i := fun j hj => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    rw [toLin_off e _ _ this]
    ring

lemma cube_one : ∀ c : Letter, c ≠ 0 → c ^ 3 = 1 := by decide +kernel

/-! ### Supports and profiles -/

/-- The support of a word on the standard sites, as a set of numbers. -/
def suppF {n : ℕ} (z : Fin n → Letter) : Finset ℕ :=
  (Finset.univ.filter fun j => z j ≠ 0).map Fin.valEmbedding

lemma suppF_decV (n x : ℕ) : suppF (decV n x) = suppN n x := by
  ext j
  simp only [suppF, suppN, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range, decV, dec, ne_eq, L4_eq_zero]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.isLt, ha⟩
  · rintro ⟨hj, h⟩
    exact ⟨⟨j, hj⟩, h, rfl⟩

lemma suppF_congr {n : ℕ} (z1 z2 : Fin n → Letter) (h : ∀ j, z1 j = 0 ↔ z2 j = 0) :
    suppF z1 = suppF z2 := by
  unfold suppF
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [ne_eq, ne_eq, h j]

omit [Fintype ι] in
lemma localProfile_embed {n : ℕ} (e : Embed n ι) (dims : List ℕ) (hn : sumN dims = n)
    (x : ι → Letter) :
    localProfile (Finset.univ.image e.site) (embGrp e dims) dims.length x =
      FP dims 0 (suppF fun j => x (e.site j)) := by
  rw [FP_eq_map]
  unfold localProfile
  refine List.map_congr_left fun g _ => ?_
  unfold wtOn
  rw [Finset.filter_filter, Finset.filter_image, Finset.card_image_of_injective _ e.inj]
  unfold suppF
  rw [Finset.filter_map, Finset.card_map, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro j _
  simp only [Function.comp_apply, embGrp_site', Fin.valEmbedding_apply, Nat.sub_zero,
    zero_add, Nat.zero_le, true_and, hn, j.isLt, and_true]
  exact and_comm

/-! ### The shape checks -/

structure ShapeFacts (dd : Data) (p : Part) : Prop where
  pos : 0 < sumN dd.dims
  small : 4 ^ dd.rows.length < 2 ^ fieldBits
  codes : ∀ v ∈ dd.rows ++ dd.reps, v.length = sumN dd.dims ∧ Codes v
  dim : dd.reps.length + 2 * dd.rows.length = sumN dd.dims
  tri : triangular (dd.rows ++ dd.reps) dd.pivots = true
  piv : ∀ c ∈ dd.pivots, c < sumN dd.dims
  iso : ∀ a ∈ dd.rows, ∀ b ∈ dd.rows, inner4 a b = 0
  orth : ∀ a ∈ dd.rows, ∀ b ∈ dd.reps, inner4 a b = 0
  dims : p.dims = dd.dims
  lt256 : sumN dd.dims < 256
  keys : ∀ u ∈ p.keys, keyOK p.dims u = true
  nodup : (p.keys.map (keyCode p.dims)).Nodup
  counts : ∀ cs ∈ p.counts, ∀ c ∈ cs, c < 2 ^ fieldBits

lemma shapeFacts {dd : Data} {p : Part} (h : shapeOK dd p = true) : ShapeFacts dd p := by
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨h1, h2, fun v hv => ⟨(h3 v hv).1, (h3 v hv).2⟩, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13⟩

/-! ### Counting -/

lemma map_fst_zip_sublist {α β : Type*} (l1 : List α) (l2 : List β) :
    ((l1.zip l2).map Prod.fst).Sublist l1 := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a l1 ih =>
    cases l2 with
    | nil => simp
    | cons b l2 =>
      simp only [List.zip_cons_cons, List.map_cons]
      exact (ih l2).cons_cons a

lemma count_eq_partCnt (dd : Data) (p : Part) (F : ShapeFacts dd p) (rep t : ℕ)
    (hth : typeHist fieldBits p t = hist fieldBits (sumN dd.dims) (low (sumN dd.dims))
      (groupTerms 0 1 dd.dims) (combos dd.rows) rep) (w : List ℕ) :
    ((combos dd.rows).map fun x =>
      if FP dd.dims 0 (suppN (sumN dd.dims) (rep ^^^ x)) = w then 1 else 0).sum = partCnt p w t := by
  have hd := F.dims
  let f : ℕ → ℕ := fun x => code (sumN dd.dims) (low (sumN dd.dims)) (groupTerms 0 1 dd.dims) (rep ^^^ x)
  have hf : ∀ x, f x = keyCode dd.dims (FP dd.dims 0 (suppN (sumN dd.dims) (rep ^^^ x))) :=
    fun x => code_eq _ F.pos F.lt256 dd.dims _
  have hfM : ∀ x ∈ combos dd.rows, f x < numPos dd.dims := fun x _ => by
    rw [hf]; exact keyCode_lt _ _ (keyOK_FP _ _ _)
  have hK1 : ∀ x ∈ p.keys.zip p.counts, keyOK dd.dims x.1 = true := fun x hx => by
    rw [← hd]; exact F.keys x.1 (List.of_mem_zip hx).1
  have hKM : ∀ x ∈ p.keys.zip p.counts, keyCode dd.dims x.1 < numPos dd.dims := fun x hx =>
    keyCode_lt _ _ (hK1 x hx)
  have hgK : ∀ x ∈ p.keys.zip p.counts, x.2.getD t 0 < 2 ^ fieldBits := by
    intro x hx
    have hc := F.counts x.2 (List.of_mem_zip hx).2
    rw [List.getD_eq_getElem?_getD]
    cases h : x.2[t]? with
    | none => simp
    | some c => simpa using hc c (List.mem_of_getElem? h)
  have hndK : ((p.keys.zip p.counts).map fun x => keyCode dd.dims x.1).Nodup := by
    have h1 := ((map_fst_zip_sublist p.keys p.counts).map (keyCode dd.dims)).nodup
      (hd ▸ F.nodup)
    rw [List.map_map] at h1
    exact h1
  let a : ℕ → ℕ := fun c => ((combos dd.rows).map fun x => if f x = c then 1 else 0).sum
  let b : ℕ → ℕ := fun c =>
    ((p.keys.zip p.counts).map fun x => if keyCode dd.dims x.1 = c then x.2.getD t 0 else 0).sum
  have hpack : ∑ c ∈ range (numPos dd.dims), a c * (2 ^ fieldBits) ^ c =
      ∑ c ∈ range (numPos dd.dims), b c * (2 ^ fieldBits) ^ c := by
    have h1 := hist_eq fieldBits (sumN dd.dims) (low (sumN dd.dims)) (groupTerms 0 1 dd.dims)
      (combos dd.rows) rep
    have h2 := typeHist_eq fieldBits p t
    rw [hth, h1, hd] at h2
    rw [← sum_pack (combos dd.rows) f (fun _ => 1) (2 ^ fieldBits) _ hfM,
      ← sum_pack (p.keys.zip p.counts) (fun x => keyCode dd.dims x.1) (fun x => x.2.getD t 0)
        (2 ^ fieldBits) _ hKM]
    simp only [one_mul, ← pow_mul]
    exact h2
  have ha : ∀ c < numPos dd.dims, a c < 2 ^ fieldBits := fun c _ =>
    lt_of_le_of_lt (sum_ite_one_le _ f c) (by rw [length_combos]; exact F.small)
  have hb : ∀ c < numPos dd.dims, b c < 2 ^ fieldBits := fun c _ =>
    sum_ite_lt _ _ _ _ (by positivity) hndK hgK c
  by_cases hw : keyOK dd.dims w = true
  · have hab := packed_eq (2 ^ fieldBits) (numPos dd.dims) (by positivity) a b ha hb hpack
      (keyCode dd.dims w) (keyCode_lt _ _ hw)
    have e1 : ((combos dd.rows).map fun x =>
        if FP dd.dims 0 (suppN (sumN dd.dims) (rep ^^^ x)) = w then 1 else 0).sum =
          a (keyCode dd.dims w) := by
      congr 1
      apply List.map_congr_left
      intro x _
      have : FP dd.dims 0 (suppN (sumN dd.dims) (rep ^^^ x)) = w ↔ f x = keyCode dd.dims w := by
        rw [hf]
        exact ⟨fun h => by rw [h], fun h => keyCode_inj _ _ _ (keyOK_FP _ _ _) hw h⟩
      exact if_congr this rfl rfl
    have e2 : partCnt p w t = b (keyCode dd.dims w) := by
      unfold partCnt
      congr 1
      apply List.map_congr_left
      intro x hx
      have : x.1 = w ↔ keyCode dd.dims x.1 = keyCode dd.dims w :=
        ⟨fun h => by rw [h], fun h => keyCode_inj _ _ _ (hK1 x hx) hw h⟩
      exact if_congr this rfl rfl
    rw [e1, e2, hab]
  · have e1 : ((combos dd.rows).map fun x =>
        if FP dd.dims 0 (suppN (sumN dd.dims) (rep ^^^ x)) = w then 1 else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [if_neg]
      intro h
      exact hw (h ▸ keyOK_FP _ _ _)
    have e2 : partCnt p w t = 0 := by
      unfold partCnt
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [if_neg]
      intro h
      exact hw (h ▸ hK1 x hx)
    rw [e1, e2]

/-! ### The fields -/

omit [Fintype ι] in
lemma supp_aux {n : ℕ} (e : Embed n ι) (C : Code (Fin n)) :
    ∀ x ∈ e.image C, ∀ i ∉ Finset.univ.image e.site, x i = 0 := by
  intro x hx i hi
  obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hx
  exact toLin_off e u i (fun j hj => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))

omit [Fintype ι] in
lemma grp_lt_aux (dd : Data) (e : Embed (sumN dd.dims) ι) (p : Part)
    (hs : shapeOK dd p = true) :
    ∀ i ∈ Finset.univ.image e.site, embGrp e dd.dims i < p.dims.length := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  rw [embGrp_site', (shapeFacts hs).dims]
  exact groupOf_lt dd.dims j.val j.isLt

omit [Fintype ι] in
lemma sizes_aux (dd : Data) (e : Embed (sumN dd.dims) ι) (p : Part)
    (hs : shapeOK dd p = true) :
    ∀ k < p.dims.length, ((Finset.univ.image e.site).filter (embGrp e dd.dims · = k)).card =
      p.dims.getD k 0 := by
  rw [(shapeFacts hs).dims]
  intro g hg
  rw [Finset.filter_image, Finset.card_image_of_injective _ e.inj]
  simp only [embGrp_site']
  rw [card_fin_filter (sumN dd.dims) (fun j => groupOf dd.dims j = g), card_group dd.dims g hg]

theorem covers_aux (hD : SelfDual D) (dd : Data) (e : Embed (sumN dd.dims) ι)
    (hle : e.image dd.code ≤ D) (p : Part) (hs : shapeOK dd p = true)
    (hr : repsOK dd p 0 (4 ^ dd.reps.length) = true) :
    ∀ v ∈ D, ∃ t < ntypes p, ∀ w : List ℕ, w.length = p.dims.length →
      localCount (e.image dd.code) (Finset.univ.image e.site) (embGrp e dd.dims)
        p.dims.length v w = partCnt p w t := by
  classical
  intro v hv
  have F := shapeFacts hs
  have hcode : dd.code = spanV (sumN dd.dims) dd.rows := code_eq_spanV dd
  have hrows : ∀ a ∈ dd.rows, Codes a := fun a ha => (F.codes a (List.mem_append_left _ ha)).2
  have hreps : ∀ a ∈ dd.reps, Codes a := fun a ha => (F.codes a (List.mem_append_right _ ha)).2
  have hlen : ∀ a ∈ dd.rows ++ dd.reps, a.length = sumN dd.dims := fun a ha => (F.codes a ha).1
  have hiso : ∀ a ∈ dd.rows, ∀ b ∈ dd.rows,
      inner (vec (sumN dd.dims) a) (vec (sumN dd.dims) b) = 0 := fun a ha b hb =>
    inner_of_inner4 _ a b (hlen a (List.mem_append_left _ ha)) (hlen b (List.mem_append_left _ hb))
      (hrows a ha) (hrows b hb) (F.iso a ha b hb)
  have horth : ∀ a ∈ dd.rows, ∀ b ∈ dd.reps,
      inner (vec (sumN dd.dims) a) (vec (sumN dd.dims) b) = 0 := fun a ha b hb =>
    inner_of_inner4 _ a b (hlen a (List.mem_append_left _ ha))
      (hlen b (List.mem_append_right _ hb)) (hrows a ha) (hreps b hb) (F.orth a ha b hb)
  have hk : Module.finrank Letter (spanV (sumN dd.dims) dd.rows) = dd.rows.length :=
    finrank_spanV dd.rows (dd.pivots.take dd.rows.length)
      (fun c hc => F.piv c (List.mem_of_mem_take hc)) (triangular_take _ _ _ F.tri)
  -- the words of the row span, listed by `combos`
  have hmemL : ∀ u, u ∈ spanV (sumN dd.dims) dd.rows ↔
      u ∈ (combos dd.rows).map (decV (sumN dd.dims)) := by
    intro u
    constructor
    · intro hu
      obtain ⟨x, hx, rfl⟩ := combos_complete _ dd.rows hrows u hu
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    · intro hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      exact combos_sound _ dd.rows hrows x hx
  have hnd : ((combos dd.rows).map (decV (sumN dd.dims))).Nodup := by
    apply nodup_of_cover _ (Finset.univ.filter fun u => u ∈ spanV (sumN dd.dims) dd.rows)
    · intro u hu
      exact (hmemL u).mp (Finset.mem_filter.mp hu).2
    · rw [List.length_map, length_combos, card_span, hk]
  -- the word `v` pulled back to the standard sites
  let y : Fin (sumN dd.dims) → Letter := fun j => e.scale j ^ 2 * v (e.site j)
  have hy : y ∈ orth (spanV (sumN dd.dims) dd.rows) := by
    intro u hu
    exact (inner_toLin e u v).symm.trans
      (hD.iso _ (hle (Submodule.mem_map_of_mem (hcode ▸ hu))) v hv)
  obtain ⟨u0, hu0, z, hz, hyz⟩ :=
    orth_decomp dd.rows dd.reps dd.pivots F.piv F.tri hiso horth F.dim y hy
  obtain ⟨rep, hrep, hrz⟩ := combos_complete _ dd.reps hreps z hz
  have hall : ∀ x ∈ combos dd.reps, repOK dd p x = true := by
    unfold repsOK at hr
    rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by rw [length_combos])] at hr
    exact List.all_eq_true.mp hr
  have hok := hall rep hrep
  simp only [repOK, typeHists, List.contains_iff_mem, List.mem_map, List.mem_range] at hok
  obtain ⟨t, ht, hth⟩ := hok
  refine ⟨t, ht, fun w _ => ?_⟩
  have hprof : ∀ u' : Fin (sumN dd.dims) → Letter,
      localProfile (Finset.univ.image e.site) (embGrp e dd.dims) dd.dims.length (v + e.toLin u') =
        FP dd.dims 0 (suppF (y + u')) := by
    intro u'
    rw [localProfile_embed e dd.dims rfl]
    congr 1
    apply suppF_congr
    intro j
    simp only [Pi.add_apply, toLin_site, y]
    have hsj := e.scale_ne j
    have key : e.scale j ^ 2 * (v (e.site j) + e.scale j * u' j) =
        e.scale j ^ 2 * v (e.site j) + u' j := by
      rw [mul_add, ← mul_assoc, ← pow_succ, cube_one _ hsj, one_mul]
    constructor
    · intro h
      rw [← key, h, mul_zero]
    · intro h
      rw [← key] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hsj)
  have step1 : localCount (e.image dd.code) (Finset.univ.image e.site) (embGrp e dd.dims)
      p.dims.length v w = (Finset.univ.filter fun u' : Fin (sumN dd.dims) → Letter =>
        u' ∈ spanV (sumN dd.dims) dd.rows ∧ FP dd.dims 0 (suppF (y + u')) = w).card := by
    unfold localCount
    rw [← Finset.card_image_of_injective _ (toLin_inj e)]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [F.dims]
    constructor
    · rintro ⟨hu, hP⟩
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
      refine ⟨u', ⟨hcode ▸ hu', ?_⟩, rfl⟩
      rw [← hprof]
      exact hP
    · rintro ⟨u', ⟨hu', hP⟩, rfl⟩
      exact ⟨Submodule.mem_map_of_mem (hcode ▸ hu'), by rw [hprof]; exact hP⟩
  have step2 : (Finset.univ.filter fun u' : Fin (sumN dd.dims) → Letter =>
        u' ∈ spanV (sumN dd.dims) dd.rows ∧ FP dd.dims 0 (suppF (y + u')) = w).card =
      (Finset.univ.filter fun u : Fin (sumN dd.dims) → Letter =>
        u ∈ spanV (sumN dd.dims) dd.rows ∧ FP dd.dims 0 (suppF (z + u)) = w).card := by
    apply Finset.card_nbij' (fun u' => u0 + u') (fun u => u - u0)
    · intro u' hu'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu' ⊢
      refine ⟨Submodule.add_mem _ hu0 hu'.1, ?_⟩
      rw [← hu'.2, hyz]
      congr 2
      abel
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      refine ⟨Submodule.sub_mem _ hu.1 hu0, ?_⟩
      rw [← hu.2, hyz]
      congr 2
      abel
    · intro u' _
      simp
    · intro u _
      simp
  have step3 : (Finset.univ.filter fun u : Fin (sumN dd.dims) → Letter =>
        u ∈ spanV (sumN dd.dims) dd.rows ∧ FP dd.dims 0 (suppF (z + u)) = w).card =
      ((combos dd.rows).map fun x =>
        if FP dd.dims 0 (suppN (sumN dd.dims) (rep ^^^ x)) = w then 1 else 0).sum := by
    rw [card_filter_list ((combos dd.rows).map (decV (sumN dd.dims)))
      (· ∈ spanV (sumN dd.dims) dd.rows) hnd hmemL, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, ← hrz, ← decV_xor, suppF_decV]
  rw [step1, step2, step3]
  exact count_eq_partCnt dd p F rep t hth w

end DesignProof

/-- **A checked design embedded in `D`.** -/
noncomputable def designLocal (hD : SelfDual D) (dd : Data) (e : Embed (sumN dd.dims) ι)
    (hle : e.image dd.code ≤ D) (p : Part) (hs : shapeOK dd p = true)
    (hr : repsOK dd p 0 (4 ^ dd.reps.length) = true) : LocalPart D p where
  sites := Finset.univ.image e.site
  sub := e.image dd.code
  grp := embGrp e dd.dims
  sub_le := hle
  supp := DesignProof.supp_aux e dd.code
  grp_lt := DesignProof.grp_lt_aux dd e p hs
  sizes := DesignProof.sizes_aux dd e p hs
  covers := DesignProof.covers_aux hD dd e hle p hs hr

/-- Standard site `0` is in group `0` when the first group is not empty. -/
theorem groupOf_zero {d : ℕ} {ds : List ℕ} (hd : 0 < d) : groupOf (d :: ds) 0 = 0 := by
  simp [groupOf, hd]

set_option linter.unusedSectionVars false in
theorem embGrp_site {n : ℕ} (e : Embed n ι) (dims : List ℕ) (j : Fin n) :
    embGrp e dims (e.site j) = groupOf dims j.val :=
  DesignProof.embGrp_site' e dims j

end Bound27
