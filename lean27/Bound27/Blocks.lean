import Bound27.BlocksAux

/-!
# The block family of a reduced code

In a reduced code every weight-four word lies in a block (`tetrad_block`).
Blocks that share a site coincide, so the distinct blocks have disjoint
sites, and the weight-four words of the code are exactly the weight-four
words of its blocks.
-/

namespace Bound27
open Theory.HermitianCode Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sites of an embedded block. -/
def bsites (b : Σ t : BlockType, Embed t.size ι) : Finset ι := univ.image b.2.site

/-- The code of an embedded block. -/
noncomputable def bcode (b : Σ t : BlockType, Embed t.size ι) : Code ι := b.2.image b.1.code

/-- The blocks of `D`: disjoint, closed under weight-four words that meet them,
and containing every weight-four word of `D`. -/
structure BlockFamily (D : Code ι) where
  blocks : List (Σ t : BlockType, Embed t.size ι)
  valid : ∀ b ∈ blocks, b.1.Valid
  le : ∀ b ∈ blocks, bcode b ≤ D
  disjoint : blocks.Pairwise fun a b => Disjoint (bsites a) (bsites b)
  closed : ∀ b ∈ blocks, ∀ y ∈ D, weight y = 4 → (∃ i ∈ bsites b, y i ≠ 0) → y ∈ bcode b
  complete : ∀ y ∈ D, weight y = 4 → ∃ b ∈ blocks, y ∈ bcode b

/-! ## Blocks that share a site -/

/-- A nonzero entry of a word of a block lies at a site of the block. -/
theorem mem_bsites_of_mem {b : Σ t : BlockType, Embed t.size ι} {y : ι → Letter}
    (hy : y ∈ bcode b) {i : ι} (hi : y i ≠ 0) : i ∈ bsites b := by
  obtain ⟨j, rfl⟩ := b.2.site_of_mem_image hy hi
  exact mem_image_of_mem _ (mem_univ j)

theorem exists_ne_zero_of_weight {y : ι → Letter} (wy : weight y = 4) : ∃ i, y i ≠ 0 := by
  by_contra h
  push Not at h
  have := weight_zero_iff.mpr (funext h)
  omega

/-- If a valid block inside `D` shares a site with a block that is closed in `D`, its
code lies in the code of the second block. -/
theorem bcode_le_of_meet {D : Code ι} {a b : Σ t : BlockType, Embed t.size ι}
    (ha : a.1.Valid) (haD : bcode a ≤ D)
    (hb : ∀ y ∈ D, weight y = 4 → (∃ i ∈ bsites b, y i ≠ 0) → y ∈ bcode b)
    (hab : ¬ Disjoint (bsites a) (bsites b)) : bcode a ≤ bcode b := by
  obtain ⟨s, hsa, hsb⟩ := Finset.not_disjoint_iff.mp hab
  obtain ⟨t, e⟩ := a
  obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp hsa
  have ht : t.Valid := ha
  have haD' : ∀ u ∈ t.code, e.toLin u ∈ D := fun u hu => haD (e.toLin_mem_image hu)
  have hne : ∀ {u : Fin t.size → Letter} {j}, u j ≠ 0 → e.toLin u (e.site j) ≠ 0 :=
    fun {u j} h => by rw [e.toLin_site]; exact mul_ne_zero (e.scale_ne j) h
  -- every weight-four word of the standard block maps into `b`
  have four : ∀ u ∈ t.code, weight u = 4 → e.toLin u ∈ bcode b := by
    intro u hu wu
    obtain ⟨j, hj⟩ := exists_ne_zero_of_weight wu
    obtain ⟨v, hv, wv, hvi, hvj⟩ := t.pair_covered ht i0 j
    have hvb : e.toLin v ∈ bcode b :=
      hb _ (haD' v hv) (by rw [e.weight_toLin]; exact wv) ⟨e.site i0, hsb, hne hvi⟩
    have hjb : e.site j ∈ bsites b := mem_bsites_of_mem hvb (hne hvj)
    exact hb _ (haD' u hu) (by rw [e.weight_toLin]; exact wu) ⟨e.site j, hjb, hne hj⟩
  show t.code.map e.toLin ≤ bcode b
  rw [Submodule.map_le_iff_le_comap]
  exact (t.span_four ht).trans (Submodule.span_le.mpr fun x hx => four x hx.1 hx.2)

/-- Valid, inside `D`, and closed under the weight-four words of `D` that meet it. -/
def GoodBlock (D : Code ι) (b : Σ t : BlockType, Embed t.size ι) : Prop :=
  b.1.Valid ∧ bcode b ≤ D ∧
    ∀ y ∈ D, weight y = 4 → (∃ i ∈ bsites b, y i ≠ 0) → y ∈ bcode b

/-- Disjoint good blocks covering any given set of weight-four words of `D`. -/
theorem exists_blocks {D : Code ι} (h : Reduced D) (S : Finset (ι → Letter))
    (hS : ∀ y ∈ S, y ∈ D ∧ weight y = 4) :
    ∃ L : List (Σ t : BlockType, Embed t.size ι), (∀ b ∈ L, GoodBlock D b) ∧
      L.Pairwise (fun a b => Disjoint (bsites a) (bsites b)) ∧
      ∀ y ∈ S, ∃ b ∈ L, y ∈ bcode b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
  | insert y S _ ih =>
    obtain ⟨L, hgood, hdisj, hcov⟩ := ih (fun z hz => hS z (mem_insert_of_mem hz))
    have hyD := hS y (mem_insert_self y S)
    by_cases hin : ∃ b ∈ L, y ∈ bcode b
    · refine ⟨L, hgood, hdisj, fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact hin
      · exact hcov z hz
    · obtain ⟨t, e, ht, hye, hle, hcl⟩ := tetrad_block h hyD.1 hyD.2
      let a : Σ t : BlockType, Embed t.size ι := ⟨t, e⟩
      have hga : GoodBlock D a := ⟨ht, hle, fun z hz wz ⟨i, hi, hzi⟩ => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
        exact hcl z hz wz ⟨j, hzi⟩⟩
      refine ⟨a :: L, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hga
        · exact hgood b hb
      · refine List.Pairwise.cons (fun b hb => ?_) hdisj
        by_contra hab
        exact hin ⟨b, hb, bcode_le_of_meet hga.1 hga.2.1 (hgood b hb).2.2 hab hye⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact ⟨a, List.mem_cons_self, hye⟩
        · obtain ⟨b, hb, hzb⟩ := hcov z hz
          exact ⟨b, List.mem_cons_of_mem _ hb, hzb⟩

theorem blockFamily {D : Code ι} (h : Reduced D) : Nonempty (BlockFamily D) := by
  classical
  obtain ⟨L, hgood, hdisj, hcov⟩ := exists_blocks h (univ.filter fun y => y ∈ D ∧ weight y = 4)
    (fun y hy => (mem_filter.mp hy).2)
  exact ⟨{ blocks := L
           valid := fun b hb => (hgood b hb).1
           le := fun b hb => (hgood b hb).2.1
           disjoint := hdisj
           closed := fun b hb => (hgood b hb).2.2
           complete := fun y hy wy => hcov y (mem_filter.mpr ⟨mem_univ _, hy, wy⟩) }⟩

/-! ## Counting the weight-four words of the blocks -/

/-- The weight-four words of an embedded block number three per tetrad. -/
theorem card_block_four (b : Σ t : BlockType, Embed t.size ι) :
    (by classical exact (univ.filter fun y : ι → Letter => y ∈ bcode b ∧ weight y = 4).card) =
      3 * b.1.lines := by
  classical
  rw [← b.1.count_four]
  unfold count
  symm
  apply Finset.card_bij (fun x _ => b.2.toLin x.val)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨b.2.toLin_mem_image x.2, by rw [b.2.weight_toLin]; exact hx⟩
  · intro x _ x' _ hxx
    exact Subtype.ext (b.2.toLin_injective hxx)
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy.1
    refine ⟨⟨u, hu⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← b.2.weight_toLin]; exact hy.2

/-- Pairwise disjoint blocks have `3 * lines` weight-four words each, all different. -/
theorem card_union_blocks (L : List (Σ t : BlockType, Embed t.size ι))
    (hd : L.Pairwise fun a b => Disjoint (bsites a) (bsites b)) :
    (by classical exact (univ.filter fun y : ι → Letter =>
        weight y = 4 ∧ ∃ b ∈ L, y ∈ bcode b).card) = (L.map fun b => 3 * b.1.lines).sum := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hd
    rw [List.map_cons, List.sum_cons, ← ih hd.2, ← card_block_four a,
      ← card_union_of_disjoint]
    · congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_union, List.mem_cons]
      constructor
      · rintro ⟨wy, b, rfl | hb, hyb⟩
        · exact Or.inl ⟨hyb, wy⟩
        · exact Or.inr ⟨wy, b, hb, hyb⟩
      · rintro (⟨hya, wy⟩ | ⟨wy, b, hb, hyb⟩)
        · exact ⟨wy, a, Or.inl rfl, hya⟩
        · exact ⟨wy, b, Or.inr hb, hyb⟩
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [mem_filter, mem_univ, true_and] at hy1 hy2
      obtain ⟨hya, wy⟩ := hy1
      obtain ⟨-, b, hb, hyb⟩ := hy2
      obtain ⟨i, hi⟩ := exists_ne_zero_of_weight wy
      exact Finset.disjoint_left.mp (hd.1 b hb) (mem_bsites_of_mem hya hi)
        (mem_bsites_of_mem hyb hi)

/-- Split the blocks into `M` and `R`: the weight-four words of `D` that avoid
the sites of `M` number three times the tetrads of `R`. -/
theorem BlockFamily.count_avoiding {D : Code ι} (F : BlockFamily D) (h : Reduced D)
    (M R : List (Σ t : BlockType, Embed t.size ι)) (hMR : (M ++ R).Perm F.blocks) :
    (by classical exact (univ.filter fun y : ι → Letter =>
        y ∈ D ∧ weight y = 4 ∧ ∀ b ∈ M, ∀ i ∈ bsites b, y i = 0).card) =
      (R.map fun b => 3 * b.1.lines).sum := by
  classical
  have hpair : (M ++ R).Pairwise fun a b => Disjoint (bsites a) (bsites b) :=
    (hMR.pairwise_iff (fun h => h.symm)).mpr F.disjoint
  rw [List.pairwise_append] at hpair
  obtain ⟨-, hR, hMR'⟩ := hpair
  rw [← card_union_blocks R hR]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hyD, wy, hav⟩
    refine ⟨wy, ?_⟩
    obtain ⟨b, hb, hyb⟩ := F.complete y hyD wy
    rcases List.mem_append.mp (hMR.mem_iff.mpr hb) with hbM | hbR
    · exfalso
      obtain ⟨i, hi⟩ := exists_ne_zero_of_weight wy
      exact hi (hav b hbM i (mem_bsites_of_mem hyb hi))
    · exact ⟨b, hbR, hyb⟩
  · rintro ⟨wy, b, hbR, hyb⟩
    have hb : b ∈ F.blocks := hMR.mem_iff.mp (List.mem_append_right _ hbR)
    refine ⟨F.le b hb hyb, wy, fun b' hb' i hi => ?_⟩
    by_contra hyi
    exact Finset.disjoint_left.mp (hMR' b' hb' b hbR) hi (mem_bsites_of_mem hyb hyi)

end Bound27
