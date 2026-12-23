import Bound27.TreeAux1

/-!
# Helpers for `Tree.lean`: the group weights `gwOf`

`gwOf_eq` writes the group weights of a word as the design's group weights of its
pullback (`FP`), the weights on the marks and the weight on the unmarked sites. With a
realized node, they add up to the weight (`gwOf_sum`); the first is one exactly when the
word is nonzero at the root (`gwOf_head`). `exists_chunks` cuts the blocks of a node into
the consecutive runs of its marks.
-/

namespace Bound27
open Theory.HermitianCode Check Design DesignAux DesignProof LayoutAux Finset

namespace TreeAux
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-! ## `FP` -/

theorem FP_sum : ∀ (ds : List ℕ) (off : ℕ) (S : Finset ℕ),
    (FP ds off S).sum = (S.filter fun j => off ≤ j ∧ j < off + sumN ds).card
  | [], off, S => by
    show 0 = _
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h
    have hs : sumN ([] : List ℕ) = 0 := rfl
    omega
  | d :: ds, off, S => by
    rw [FP, List.sum_cons, FP_sum ds (off + d) S, ← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      have hs : sumN (d :: ds) = d + sumN ds := rfl
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases h : j < off + d
        · exact Or.inl ⟨h1, h2, h⟩
        · exact Or.inr ⟨h1, by omega, by omega⟩
    · rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2
      omega

theorem card_filter_zero (S : Finset ℕ) :
    (S.filter fun j => 0 ≤ j ∧ j < 0 + 1).card = if 0 ∈ S then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, -, h2⟩; omega
    · rintro rfl; exact ⟨h, le_rfl, by omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj ⟨_, h2⟩
    have : j = 0 := by omega
    exact h (this ▸ hj)

theorem length_FP : ∀ (ds : List ℕ) (off : ℕ) (S : Finset ℕ), (FP ds off S).length = ds.length
  | [], _, _ => rfl
  | d :: ds, off, S => by rw [FP, List.length_cons, length_FP ds (off + d) S, List.length_cons]

theorem card_suppF {n : ℕ} (y : Fin n → Letter) :
    (suppF y).card = (Finset.univ.filter fun j => y j ≠ 0).card := by
  rw [suppF, Finset.card_map]

theorem lt_of_mem_suppF {n : ℕ} {y : Fin n → Letter} {j : ℕ} (h : j ∈ suppF y) : j < n := by
  simp only [suppF, Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply] at h
  obtain ⟨a, -, rfl⟩ := h
  exact a.isLt

theorem mem_suppF {n : ℕ} {y : Fin n → Letter} (j : Fin n) : j.val ∈ suppF y ↔ y j ≠ 0 := by
  simp [suppF, Fin.val_inj]

/-! ## Sites -/

theorem wtOn_union {S T : Finset ι} (h : Disjoint S T) (x : ι → Letter) :
    wtOn (S ∪ T) x = wtOn S x + wtOn T x := by
  unfold wtOn
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem weight_eq_wtOn (x : ι → Letter) : weight x = wtOn Finset.univ x := rfl

theorem wtOn_embSites {n : ℕ} (emb : Embed n ι) (x : ι → Letter) :
    wtOn (embSites emb) x = (Finset.univ.filter fun j => x (emb.site j) ≠ 0).card := by
  unfold wtOn embSites
  rw [Finset.filter_image, Finset.card_image_of_injective _ emb.inj]

theorem blockSites_append (A B : List (Σ t : BlockType, Embed t.size ι)) :
    blockSites (A ++ B) = blockSites A ∪ blockSites B := by
  ext i
  simp only [Finset.mem_union, mem_blockSites, List.mem_append]
  constructor
  · rintro ⟨b, hb | hb, hi⟩
    · exact Or.inl ⟨b, hb, hi⟩
    · exact Or.inr ⟨b, hb, hi⟩
  · rintro (⟨b, hb, hi⟩ | ⟨b, hb, hi⟩)
    · exact ⟨b, Or.inl hb, hi⟩
    · exact ⟨b, Or.inr hb, hi⟩

theorem disjoint_blockSites {A B : List (Σ t : BlockType, Embed t.size ι)}
    (h : (A ++ B).Pairwise fun a b => Disjoint (bsites a) (bsites b)) :
    Disjoint (blockSites A) (blockSites B) := by
  rw [List.pairwise_append] at h
  rw [Finset.disjoint_left]
  intro i hA hB
  obtain ⟨a, ha, hia⟩ := mem_blockSites.mp hA
  obtain ⟨b, hb, hib⟩ := mem_blockSites.mp hB
  exact Finset.disjoint_left.mp (h.2.2 a ha b hb) hia hib

theorem wtOn_blockSites_flatten :
    ∀ (cs : List (List (Σ t : BlockType, Embed t.size ι))),
    cs.flatten.Pairwise (fun a b => Disjoint (bsites a) (bsites b)) → ∀ x : ι → Letter,
    wtOn (blockSites cs.flatten) x = (cs.map fun B => wtOn (blockSites B) x).sum
  | [], _, x => by simp [blockSites, wtOn]
  | c :: cs, h, x => by
    rw [List.flatten_cons] at h ⊢
    rw [blockSites_append, wtOn_union (disjoint_blockSites h),
      wtOn_blockSites_flatten cs (List.pairwise_append.mp h).2.1 x, List.map_cons, List.sum_cons]

/-! ## Chunks -/

theorem markSites_cons (m : Mark) (ms : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι)) :
    markSites (m :: ms) bs = blockSites (bs.take m.blocks.length) ::
      markSites ms (bs.drop m.blocks.length) := rfl

theorem length_markSites : ∀ (ms : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι)),
    (markSites ms bs).length = ms.length
  | [], _ => rfl
  | m :: ms, bs => by
    rw [markSites_cons, List.length_cons, length_markSites ms, List.length_cons]

/-- The blocks of the marks, consecutive runs. -/
theorem exists_chunks : ∀ (ms : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι)),
    bs.map (·.1) = ms.flatMap Mark.blocks →
    ∃ cs : List (List (Σ t : BlockType, Embed t.size ι)), bs = cs.flatten ∧
      List.Forall₂ (fun m B => B.map (·.1) = m.blocks) ms cs ∧
      markSites ms bs = cs.map blockSites
  | [], bs, h => by
    have : bs = [] := by simpa using h
    subst this
    exact ⟨[], rfl, List.Forall₂.nil, rfl⟩
  | m :: ms, bs, h => by
    have hmap1 : (bs.take m.blocks.length).map (·.1) = m.blocks := by
      rw [List.map_take, h, List.flatMap_cons, List.take_left' rfl]
    have hmap2 : (bs.drop m.blocks.length).map (·.1) = ms.flatMap Mark.blocks := by
      rw [List.map_drop, h, List.flatMap_cons, List.drop_left' rfl]
    obtain ⟨cs, hcs, hF, hms⟩ := exists_chunks ms _ hmap2
    refine ⟨bs.take m.blocks.length :: cs, ?_, List.Forall₂.cons hmap1 hF, ?_⟩
    · rw [List.flatten_cons, ← hcs, List.take_append_drop]
    · rw [markSites_cons, hms, List.map_cons]

/-! ## The group weights -/

theorem gwOf_eq {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (hn : sumN dims = n)
    (others : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι)) (x : ι → Letter) :
    gwOf emb dims others bs x = FP dims 0 (suppF fun j => x (emb.site j)) ++
      (markSites others bs).map (fun S => wtOn S x) ++
      [wtOn (embSites emb ∪ blockSites bs)ᶜ x] := by
  rw [← localProfile_embed emb dims hn x]
  simp only [gwOf]
  congr 2
  unfold localProfile
  congr 1
  funext g
  congr 1
  ext i
  simp [embSites]

theorem length_gwOf {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (hn : sumN dims = n)
    (others : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι)) (x : ι → Letter) :
    (gwOf emb dims others bs x).length = dims.length + others.length + 1 := by
  rw [gwOf_eq emb dims hn]
  simp [length_FP, length_markSites]
  omega

theorem gwOf_take {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (hn : sumN dims = n)
    (others : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι)) (x : ι → Letter) :
    (gwOf emb dims others bs x).take dims.length = FP dims 0 (suppF fun j => x (emb.site j)) := by
  rw [gwOf_eq emb dims hn, List.append_assoc, List.take_left' (length_FP _ _ _)]

theorem gwOf_marks {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (hn : sumN dims = n)
    (others : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι)) (x : ι → Letter) :
    ((gwOf emb dims others bs x).drop dims.length).take others.length =
      (markSites others bs).map (fun S => wtOn S x) := by
  rw [gwOf_eq emb dims hn, List.append_assoc, List.drop_left' (length_FP _ _ _),
    List.take_left' (by simp [length_markSites])]

theorem gwOf_last {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (hn : sumN dims = n)
    (others : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι)) (x : ι → Letter) :
    (gwOf emb dims others bs x).getLastD 0 = wtOn (embSites emb ∪ blockSites bs)ᶜ x := by
  rw [gwOf_eq emb dims hn, List.getLastD_eq_getLast?, List.getLast?_concat]
  rfl

theorem gwOf_congr {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (others : List Mark)
    (bs : List (Σ t : BlockType, Embed t.size ι)) {x y : ι → Letter}
    (h : ∀ i, x i = 0 ↔ y i = 0) : gwOf emb dims others bs x = gwOf emb dims others bs y := by
  simp only [gwOf, wtOn, ne_eq, h]

theorem gwOf_smul {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (others : List Mark)
    (bs : List (Σ t : BlockType, Embed t.size ι)) {c : Letter} (hc : c ≠ 0) (x : ι → Letter) :
    gwOf emb dims others bs (c • x) = gwOf emb dims others bs x :=
  gwOf_congr emb dims others bs fun i => by simp [hc]

/-- The first group weight: whether the word is nonzero at the root. -/
theorem gwOf_head {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (hn : sumN dims = n)
    (hd : dims.head? = some 1) (h0 : 0 < n) (others : List Mark)
    (bs : List (Σ t : BlockType, Embed t.size ι)) (x : ι → Letter) :
    (gwOf emb dims others bs x).headD 0 = if x (emb.site ⟨0, h0⟩) ≠ 0 then 1 else 0 := by
  obtain ⟨ds, rfl⟩ : ∃ ds, dims = 1 :: ds := by
    cases dims with
    | nil => simp at hd
    | cons d ds => simp at hd; exact ⟨ds, by rw [hd]⟩
  rw [gwOf_eq emb _ hn, List.append_assoc, FP, List.cons_append, List.headD_cons,
    card_filter_zero]
  congr 1
  exact propext (mem_suppF (y := fun j => x (emb.site j)) ⟨0, h0⟩)

/-- The weights add up to the weight. -/
theorem gwOf_sum {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (hn : sumN dims = n)
    (others : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι))
    (htypes : bs.map (·.1) = others.flatMap Mark.blocks)
    (hdisj : bs.Pairwise fun a b => Disjoint (bsites a) (bsites b))
    (hdisj' : ∀ b ∈ bs, Disjoint (embSites emb) (bsites b)) (x : ι → Letter) :
    (gwOf emb dims others bs x).sum = weight x := by
  obtain ⟨cs, rfl, -, hms⟩ := exists_chunks others bs htypes
  rw [gwOf_eq emb dims hn, hms, List.sum_append, List.sum_append, FP_sum, List.map_map,
    List.sum_singleton]
  have h1 : ((suppF fun j => x (emb.site j)).filter fun j => 0 ≤ j ∧ j < 0 + sumN dims) =
      suppF fun j => x (emb.site j) := by
    apply Finset.filter_true_of_mem
    intro j hj
    exact ⟨Nat.zero_le _, by rw [hn]; simpa using lt_of_mem_suppF hj⟩
  have hD : Disjoint (embSites emb) (blockSites cs.flatten) := by
    rw [Finset.disjoint_right]
    intro i hi hi'
    obtain ⟨b, hb, hib⟩ := mem_blockSites.mp hi
    exact Finset.disjoint_left.mp (hdisj' b hb) hi' hib
  rw [h1, card_suppF, ← wtOn_embSites]
  have h2 : (cs.map ((fun S => wtOn S x) ∘ blockSites)).sum = wtOn (blockSites cs.flatten) x := by
    rw [wtOn_blockSites_flatten cs hdisj x]
    rfl
  rw [h2, ← wtOn_union hD, weight_eq_wtOn, ← wtOn_union disjoint_compl_right,
    Finset.union_compl]

/-- A nonzero weight on a mark meets one of its blocks. -/
theorem exists_of_mark {others : List Mark} {bs : List (Σ t : BlockType, Embed t.size ι)}
    {S : Finset ι} (hS : S ∈ markSites others bs) (htypes : bs.map (·.1) = others.flatMap Mark.blocks)
    {x : ι → Letter} (hx : wtOn S x ≠ 0) : ∃ b ∈ bs, ∃ i ∈ bsites b, x i ≠ 0 := by
  obtain ⟨cs, rfl, -, hms⟩ := exists_chunks others bs htypes
  rw [hms] at hS
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hS
  obtain ⟨i, hi⟩ : ∃ i, i ∈ (blockSites c).filter fun i => x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem h))
  rw [Finset.mem_filter] at hi
  obtain ⟨b, hb, hib⟩ := mem_blockSites.mp hi.1
  exact ⟨b, List.mem_flatten.mpr ⟨c, hc, hb⟩, i, hib, hi.2⟩

end TreeAux

end Bound27
