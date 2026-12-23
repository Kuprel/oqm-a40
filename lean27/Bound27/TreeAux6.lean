import Bound27.TreeAux5

/-!
# Helpers for `Tree.lean`: the rows of a placement and the child node

* `embOf_word`, `embOf_design`, `embOf_block`: the images of the rows of a placement under
  `embOf`: the word itself, the design's rows, the blocks' rows;
* `child_real`: the child node is realized.
-/

namespace Bound27
open Theory.HermitianCode Check Design DesignAux LayoutAux Finset

namespace TreeAux
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}
  {F : BlockFamily D} {root : ι} {dd : Data} {others : List Mark}
  {R : NodeReal F root dd others} {z : ι → Letter}

/-- The word of the placement is `z`. -/
theorem embOf_word (md : MeetData R z) :
    (embOf md).toLin (vec (sitePairs md).length (codesOf R z ++
      (metList md).flatMap (fun x => rep x.1.1 x.2) ++
      List.replicate (freshSites R z).length 1)) = z := by
  have hlA : (pairsOf R.emb).length = (codesOf R z).length := by
    rw [length_pairsOf, codesOf_length]
  have hrep : ∀ x ∈ metList md, (pairsOf x.1.2).length = (rep x.1.1 x.2).length := by
    intro x hx
    rw [length_pairsOf, rep_length_of md x hx]
  have hlB : ((metList md).flatMap fun x => pairsOf x.1.2).length =
      ((metList md).flatMap fun x => rep x.1.1 x.2).length := by
    rw [List.length_flatMap, List.length_flatMap]
    congr 1
    exact List.map_congr_left hrep
  have hlAB : (pairsOf R.emb ++ (metList md).flatMap fun x => pairsOf x.1.2).length =
      (codesOf R z ++ (metList md).flatMap fun x => rep x.1.1 x.2).length := by
    rw [List.length_append, List.length_append, hlA, hlB]
  refine ofList_toLin _ _ _ _ ?_ z ?_ ?_
  · unfold sitePairs
    rw [List.length_append, List.length_append, List.length_append, hlAB, List.length_map,
      List.length_replicate, List.length_append]
  · intro q hq
    unfold sitePairs at hq
    rw [List.zip_append hlAB, List.zip_append hlA] at hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨j, h1, h2⟩ := mem_zip_pairsOf codesOf_length hq
        rw [h1, h2]
        exact codesOf_getD j
      · rw [zip_flatMap _ _ _ hrep] at hq
        obtain ⟨x, hx, hqx⟩ := List.mem_flatMap.mp hq
        obtain ⟨j, h1, h2⟩ := mem_zip_pairsOf (rep_length_of md x hx) hqx
        rw [h1, h2]
        exact (md.hnf x hx j).symm
    · have h1 := (List.of_mem_zip hq).1
      have h2 := List.eq_of_mem_replicate (List.of_mem_zip hq).2
      obtain ⟨i, -, hi⟩ := List.mem_map.mp h1
      rw [h2, ← hi, L4_one, mul_one]
  · intro m hm
    by_contra hzm
    apply hm
    rw [mem_sitePairs]
    by_cases h1 : m ∈ embSites R.emb
    · exact Or.inl h1
    by_cases h2 : m ∈ blockSites R.bs
    · obtain ⟨b, hb, hmb⟩ := mem_blockSites.mp h2
      rcases List.mem_append.mp (md.hperm.mem_iff.mpr hb) with hb | hb
      · obtain ⟨x, hx, hbx⟩ := forall₂_mem_left md.hrel b hb
        exact Or.inr (Or.inl ⟨x, hx, by rw [hbx.2.1]; exact hmb⟩)
      · exact absurd (md.hunmet b hb m hmb) hzm
    · exact Or.inr (Or.inr (mem_freshSites.mpr ⟨fun h => (Finset.mem_union.mp h).elim h1 h2, hzm⟩))

/-- A design row of the placement maps to the design's row. -/
theorem embOf_design (md : MeetData R z) (r : List ℕ) (hr : r.length = sumN dd.dims) (a c : ℕ)
    (ha : a = 0) (hc : a + r.length + c = (sitePairs md).length) :
    (embOf md).toLin (vec (sitePairs md).length (List.replicate a 0 ++ r ++ List.replicate c 0)) =
      R.emb.toLin (vec _ r) := by
  subst ha
  let C := (metList md).flatMap (fun x => pairsOf x.1.2) ++ (freshSites R z).map fun i => (i, z i)
  have hss : sitePairs md = [] ++ pairsOf R.emb ++ C := by
    simp only [sitePairs, C, List.nil_append, List.append_assoc]
  have hC : C.length = c := by
    have := congrArg List.length hss
    rw [List.length_append, List.length_append, length_pairsOf] at this
    simp only [List.length_nil] at this
    omega
  have key := ofList_piece (sitePairs md) [] C R.emb hss (nodup_sitePairs md) (ne_sitePairs md) r hr
  rw [List.length_nil, hC] at key
  exact key

/-- A row of a met block maps to the block's row. -/
theorem embOf_block (md : MeetData R z) (M₁ M₂ : List ((Σ t : BlockType, Embed t.size ι) × ℕ))
    (x : (Σ t : BlockType, Embed t.size ι) × ℕ) (hM : metList md = M₁ ++ x :: M₂)
    (r : List ℕ) (hr : r.length = x.1.1.size) (a c : ℕ)
    (ha : a = sumN dd.dims + (M₁.map fun x => x.1.1.size).sum)
    (hc : a + r.length + c = (sitePairs md).length) :
    (embOf md).toLin (vec (sitePairs md).length (List.replicate a 0 ++ r ++ List.replicate c 0)) =
      x.1.2.toLin (vec _ r) := by
  let A := pairsOf R.emb ++ M₁.flatMap (fun x => pairsOf x.1.2)
  let C := M₂.flatMap (fun x => pairsOf x.1.2) ++ (freshSites R z).map fun i => (i, z i)
  have hss : sitePairs md = A ++ pairsOf x.1.2 ++ C := by
    simp only [sitePairs, A, C, hM, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hA : A.length = a := by
    simp only [A, List.length_append, length_pairsOf, length_flatMap_pairsOf, ha]
  have hC : C.length = c := by
    have := congrArg List.length hss
    rw [List.length_append, List.length_append, length_pairsOf, hA] at this
    omega
  have key := ofList_piece (sitePairs md) A C x.1.2 hss (nodup_sitePairs md) (ne_sitePairs md) r hr
  rw [hA, hC] at key
  exact key

/-! ## The child node -/

theorem perm_range_facts {T : ℕ} {order : List ℕ} (horder : order.Perm (List.range T)) :
    order.length = T ∧ order.Nodup ∧ ∀ a ∈ order, a < T := by
  refine ⟨by rw [horder.length_eq, List.length_range], horder.nodup_iff.mpr List.nodup_range,
    fun a ha => List.mem_range.mp (horder.mem_iff.mp ha)⟩

/-- **The child is realized.** -/
theorem child_real (R : NodeReal F root dd others) {T : ℕ} (embP : Embed T ι)
    (rows : List (List ℕ))
    (hrowsD : ∀ r ∈ rows, embP.toLin (vec T r) ∈ D)
    (hdes : R.emb.image dd.code ≤ embP.image (spanV T rows))
    (Mb bs' : List (Σ t : BlockType, Embed t.size ι)) (hperm : (Mb ++ bs').Perm R.bs)
    (hMb : ∀ b ∈ Mb, bcode b ≤ embP.image (spanV T rows))
    (hsite0 : ∀ h : 0 < T, embP.site ⟨0, h⟩ = root)
    (hdisjP : ∀ b ∈ bs', ∀ j, embP.site j ∉ bsites b)
    (left : List Mark) (htypes : bs'.map (·.1) = left.flatMap Mark.blocks)
    (order : List ℕ) (horder : order.Perm (List.range T)) (h0 : order.head? = some 0)
    (dd' : Data) (hT : sumN dd'.dims = T)
    (hspan : spanV T dd'.rows = spanV T (rows.map fun r => order.map (r.getD · 0))) :
    ∃ R' : NodeReal F root dd' left, R'.bs = bs' := by
  obtain ⟨hlen, hnd, hlt⟩ := perm_range_facts horder
  have hTpos : 0 < T := by
    rw [← hlen]
    cases order with
    | nil => simp at h0
    | cons a l => simp
  have hσlt : ∀ j : Fin T, order.getD j 0 < T := by
    intro j
    rw [getD_eq_getElem' _ _ (by omega)]
    exact hlt _ (List.getElem_mem _)
  let σ : Fin T → Fin T := fun j => ⟨order.getD j 0, hσlt j⟩
  have hσ : Function.Injective σ := by
    intro a b hab
    have h1 : order.getD a 0 = order.getD b 0 := congrArg Fin.val hab
    rw [getD_eq_getElem' _ _ (by omega), getD_eq_getElem' _ _ (by omega)] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hσ0 : σ ⟨0, hTpos⟩ = ⟨0, hTpos⟩ := by
    apply Fin.ext
    show order.getD 0 0 = 0
    cases order with
    | nil => simp at h0
    | cons a l => simp at h0; simp [h0]
  let emb₁ := reorder embP σ hσ
  let emb' := castE hT.symm emb₁
  have himage : emb'.image dd'.code = embP.image (spanV T rows) := by
    rw [DesignProof.code_eq_spanV, castE_image, hspan, image_spanV, image_spanV]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨r, hr, (reorder_toLin embP σ hσ r _ ?_).symm⟩
      intro j
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.getD_some]
      rw [← getD_eq_getElem' order 0 (by omega)]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨_, ⟨r, hr, rfl⟩, reorder_toLin embP σ hσ r _ ?_⟩
      intro j
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.getD_some]
      rw [← getD_eq_getElem' order 0 (by omega)]
  have hpair := (hperm.pairwise_iff (fun h => h.symm)).mpr R.hdisj
  have hrange : ∀ i, i ∈ embSites emb' → ∃ j, embP.site j = i := by
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
    have h1 : ∃ j, emb'.site j = i := ⟨j, hj⟩
    rw [castE_range] at h1
    exact (reorder_range embP σ hσ i).mp h1
  refine ⟨{ emb := emb'
            h0 := by rw [hT]; exact hTpos
            hroot := ?_
            hle := ?_
            bs := bs'
            hbs := fun b hb => R.hbs b (hperm.mem_iff.mp (List.mem_append_right _ hb))
            htypes := htypes
            hdisj := (List.pairwise_append.mp hpair).2.1
            hdisj' := ?_
            hcover := ?_ }, rfl⟩
  · rw [castE_site_zero hT.symm emb₁ _ hTpos]
    show embP.site (σ ⟨0, hTpos⟩) = root
    rw [hσ0]
    exact hsite0 hTpos
  · rw [himage]
    exact image_spanV_le embP rows hrowsD
  · intro b hb
    rw [Finset.disjoint_left]
    intro i hi hib
    obtain ⟨j, rfl⟩ := hrange i hi
    exact hdisjP b hb j hib
  · intro b hb
    rw [himage]
    rcases R.hcover b hb with hb' | hle
    · rcases List.mem_append.mp (hperm.mem_iff.mpr hb') with hb'' | hb''
      · exact Or.inr (hMb b hb'')
      · exact Or.inl hb''
    · exact Or.inr (hle.trans hdes)

end TreeAux

end Bound27
