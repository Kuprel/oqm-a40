import Bound27.TreeAux4

/-!
# Helpers for `Tree.lean`: the embedding of a placement and the child node

Given the meeting data of a weight-six word `z` through the root, `embOf` places the new
standard sites: the design's sites, the met blocks (re-embedded, in order) and the further
sites of `z` (`freshSites`). The rows of a placement map to the design's rows
(`embOf_design`), the blocks' rows (`embOf_block`) and `z` (`embOf_word`).

`child_real`: an embedding of the placement whose rows' span, up to an order of the sites,
is the child's design, realizes the child node.
-/

namespace Bound27
open Theory.HermitianCode Check Design DesignAux LayoutAux Finset

namespace TreeAux
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-! ## Pieces -/

/-- The sites and scales of an embedding. -/
def pairsOf {n : ℕ} (e : Embed n ι) : List (ι × Letter) := List.ofFn fun j => (e.site j, e.scale j)

theorem length_pairsOf {n : ℕ} (e : Embed n ι) : (pairsOf e).length = n := by simp [pairsOf]

theorem map_fst_pairsOf {n : ℕ} (e : Embed n ι) : (pairsOf e).map Prod.fst = List.ofFn e.site := by
  simp [pairsOf, List.map_ofFn, Function.comp_def]

theorem mem_map_fst_pairsOf {n : ℕ} (e : Embed n ι) (i : ι) :
    i ∈ (pairsOf e).map Prod.fst ↔ ∃ j, e.site j = i := by
  rw [map_fst_pairsOf, List.mem_ofFn]

theorem mem_pairsOf {n : ℕ} {e : Embed n ι} {q : ι × Letter} (h : q ∈ pairsOf e) :
    ∃ j, q = (e.site j, e.scale j) := by
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp h
  exact ⟨j, hj.symm⟩

theorem mem_zip_pairsOf {n : ℕ} {e : Embed n ι} {l : List ℕ} (hl : l.length = n)
    {q : (ι × Letter) × ℕ} (h : q ∈ (pairsOf e).zip l) :
    ∃ j : Fin n, q.1 = (e.site j, e.scale j) ∧ q.2 = l.getD j 0 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  have hk1 : k < n := by simpa [length_pairsOf, hl] using hk
  refine ⟨⟨k, hk1⟩, ?_, ?_⟩
  · simp [pairsOf]
  · simp only [List.getElem_zip]
    rw [getD_eq_getElem' _ _ (by omega)]

theorem zip_flatMap {α β γ : Type*} (L : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ x ∈ L, (f x).length = (g x).length) :
    (L.flatMap f).zip (L.flatMap g) = L.flatMap fun x => (f x).zip (g x) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.flatMap_cons]
    rw [List.zip_append (h x List.mem_cons_self),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem length_flatMap_pairsOf (M : List ((Σ t : BlockType, Embed t.size ι) × ℕ)) :
    (M.flatMap fun x => pairsOf x.1.2).length = (M.map fun x => x.1.1.size).sum := by
  induction M with
  | nil => rfl
  | cons x M ih => simp [List.flatMap_cons, length_pairsOf, ih]

/-- The image of a row placed on one piece of a list of distinct sites. -/
theorem ofList_piece {n : ℕ} (ss A C : List (ι × Letter)) (e : Embed n ι)
    (hss : ss = A ++ pairsOf e ++ C) (hnd : (ss.map Prod.fst).Nodup) (hne : ∀ q ∈ ss, q.2 ≠ 0)
    (r : List ℕ) (hr : r.length = n) :
    (ofList ss hnd hne).toLin (vec ss.length
      (List.replicate A.length 0 ++ r ++ List.replicate C.length 0)) = e.toLin (vec n r) := by
  have hnd' := hnd
  rw [hss, List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hnd'
  obtain ⟨⟨-, -, hAB⟩, -, hABC⟩ := hnd'
  have hoff : ∀ m, m ∉ (pairsOf e).map Prod.fst → e.toLin (vec n r) m = 0 := by
    intro m hm
    refine Embed.toLin_off _ _ (fun j hj => hm ?_)
    rw [mem_map_fst_pairsOf]
    exact ⟨j, hj⟩
  have hl1 : (A ++ pairsOf e).length = (List.replicate A.length 0 ++ r).length := by
    simp [length_pairsOf, hr]
  have hl2 : A.length = (List.replicate A.length 0).length := by simp
  refine ofList_toLin ss hnd hne _ (by subst hss; simp [length_pairsOf, hr]) _ ?_ ?_
  · intro q hq
    rw [hss, List.zip_append hl1, List.zip_append hl2] at hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · have h1 := (List.of_mem_zip hq).1
        have h2 := List.eq_of_mem_replicate (List.of_mem_zip hq).2
        rw [h2, L4_zero, mul_zero, hoff]
        intro hm
        exact hAB q.1.1 (List.mem_map_of_mem h1) q.1.1 hm rfl
      · obtain ⟨j, h1, h2⟩ := mem_zip_pairsOf hr hq
        rw [h1, h2]
        simp only
        rw [Embed.toLin_site]
        rfl
    · have h1 := (List.of_mem_zip hq).1
      have h2 := List.eq_of_mem_replicate (List.of_mem_zip hq).2
      rw [h2, L4_zero, mul_zero, hoff]
      intro hm
      exact hABC q.1.1 (List.mem_append_right _ hm) q.1.1 (List.mem_map_of_mem h1) rfl
  · intro m hm
    apply hoff
    intro hm'
    apply hm
    rw [hss, List.map_append, List.map_append]
    exact List.mem_append_left _ (List.mem_append_right _ hm')

/-! ## The embedding of a placement -/

/-- The sites of `z` outside the design and the blocks. -/
noncomputable def freshSites {F : BlockFamily D} {root : ι} {dd : Data} {others : List Mark}
    (R : NodeReal F root dd others) (z : ι → Letter) : List ι :=
  (((embSites R.emb ∪ blockSites R.bs)ᶜ).filter fun i => z i ≠ 0).toList

/-- The codes of the pullback of `z` to the design's sites. -/
def codesOf {F : BlockFamily D} {root : ι} {dd : Data} {others : List Mark}
    (R : NodeReal F root dd others) (z : ι → Letter) : List ℕ :=
  List.ofFn fun j => letterCode (R.emb.pull z j)

variable {F : BlockFamily D} {root : ι} {dd : Data} {others : List Mark}
  {R : NodeReal F root dd others} {z : ι → Letter}

/-- The met blocks, in order. -/
def metList (md : MeetData R z) : List ((Σ t : BlockType, Embed t.size ι) × ℕ) :=
  (md.parts.map (·.1)).flatten

/-- The blocks left. -/
def leftList (md : MeetData R z) : List (Σ t : BlockType, Embed t.size ι) :=
  (md.parts.map (·.2)).flatten

/-- The sites and scales of the placement. -/
noncomputable def sitePairs (md : MeetData R z) : List (ι × Letter) :=
  pairsOf R.emb ++ (metList md).flatMap (fun x => pairsOf x.1.2) ++
    (freshSites R z).map fun i => (i, z i)

theorem mem_freshSites {i : ι} : i ∈ freshSites R z ↔
    i ∉ embSites R.emb ∪ blockSites R.bs ∧ z i ≠ 0 := by
  simp [freshSites]

theorem length_freshSites : (freshSites R z).length = wtOn (embSites R.emb ∪ blockSites R.bs)ᶜ z := by
  rw [freshSites, Finset.length_toList]
  rfl

theorem nodup_freshSites : (freshSites R z).Nodup := Finset.nodup_toList _

theorem codesOf_length : (codesOf R z).length = sumN dd.dims := by simp [codesOf]

theorem codesOf_lt : ∀ a ∈ codesOf R z, a < 4 := by
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact letterCode_lt _

theorem codesOf_getD (j : Fin (sumN dd.dims)) :
    R.emb.scale j * L4 ((codesOf R z).getD j 0) = z (R.emb.site j) := by
  unfold codesOf
  rw [getD_eq_getElem' _ _ (by simp), List.getElem_ofFn, L4_letterCode, Embed.pull]
  exact letter_mul_sq _ _ (R.emb.scale_ne j)

theorem codesOf_ne (j : Fin (sumN dd.dims)) :
    (codesOf R z).getD j 0 ≠ 0 ↔ z (R.emb.site j) ≠ 0 := by
  rw [← codesOf_getD (z := z) j, ← L4_ne_zero]
  · constructor
    · intro h; exact mul_ne_zero (R.emb.scale_ne j) h
    · intro h h'; exact h (by rw [h', mul_zero])
  · unfold codesOf
    rw [getD_eq_getElem' _ _ (by simp), List.getElem_ofFn]
    exact letterCode_lt _

theorem codesOf_head (h1 : z (R.emb.site ⟨0, R.h0⟩) = R.emb.scale ⟨0, R.h0⟩) :
    (codesOf R z).head? = some 1 := by
  have hpos := R.h0
  have hp : R.emb.pull z ⟨0, R.h0⟩ = 1 := by
    rw [Embed.pull, h1, ← pow_succ]
    exact DesignProof.cube_one _ (R.emb.scale_ne _)
  unfold codesOf
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
  simp only [Option.some.injEq]
  rw [hp, letterCode_one]

theorem forall₂_mem_right {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ y ∈ l₂, ∃ a ∈ l₁, P a y
  | [], [], _, y, hy => by simp at hy
  | a :: l₁, x :: l₂, List.Forall₂.cons h1 h2, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := forall₂_mem_right h2 y hy
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem forall₂_mem_left {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ a ∈ l₁, ∃ y ∈ l₂, P a y
  | [], [], _, a, ha => by simp at ha
  | a :: l₁, x :: l₂, List.Forall₂.cons h1 h2, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, List.mem_cons_self, h1⟩
    · obtain ⟨y, hy, h⟩ := forall₂_mem_left h2 b hb
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem pairwise_of_forall₂ {α β : Type*} {P : α → β → Prop} {Q : α → α → Prop}
    {Q' : β → β → Prop} (hQ : ∀ a b x y, P a x → P b y → Q a b → Q' x y) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → l₁.Pairwise Q → l₂.Pairwise Q'
  | [], [], _, _ => List.Pairwise.nil
  | a :: l₁, x :: l₂, List.Forall₂.cons h1 h2, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun y hy => ?_, pairwise_of_forall₂ hQ h2 hp.2⟩
    obtain ⟨b, hb, hby⟩ := forall₂_mem_right h2 y hy
    exact hQ a b x y h1 hby (hp.1 b hb)

theorem mem_bsites_iff (b : Σ t : BlockType, Embed t.size ι) (i : ι) :
    i ∈ bsites b ↔ ∃ j, b.2.site j = i := by
  simp [bsites]

/-- The met blocks of a mark have the mark's type and a meeting number of it. -/
theorem metList_hits (md : MeetData R z) : ∀ x ∈ metList md, x.2 ∈ hits x.1.1 := by
  intro x hx
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  obtain ⟨m, -, hmq⟩ := forall₂_mem_right md.hparts q hq
  have := hmq.1 x hxl
  rw [this.1]
  exact this.2

theorem rep_length_of (md : MeetData R z) : ∀ x ∈ metList md,
    (rep x.1.1 x.2).length = x.1.1.size := fun x hx => (rep_facts _ _ (metList_hits md x hx)).1

theorem pairwise_Mb (md : MeetData R z) :
    (md.Mb ++ leftList md).Pairwise fun a b => Disjoint (bsites a) (bsites b) :=
  (md.hperm.pairwise_iff (fun h => h.symm)).mpr R.hdisj

theorem mem_bs_of_Mb (md : MeetData R z) {b : Σ t : BlockType, Embed t.size ι} (hb : b ∈ md.Mb) :
    b ∈ R.bs := md.hperm.mem_iff.mp (List.mem_append_left _ hb)

theorem mem_bs_of_left (md : MeetData R z) {b : Σ t : BlockType, Embed t.size ι}
    (hb : b ∈ leftList md) : b ∈ R.bs := md.hperm.mem_iff.mp (List.mem_append_right _ hb)

theorem pairwise_metList (md : MeetData R z) :
    (metList md).Pairwise fun x y => Disjoint (bsites x.1) (bsites y.1) :=
  pairwise_of_forall₂ (fun a b x y hax hby hab => by rw [hax.2.1, hby.2.1]; exact hab) md.hrel
    (List.pairwise_append.mp (pairwise_Mb md)).1

theorem metList_sites (md : MeetData R z) {x : (Σ t : BlockType, Embed t.size ι) × ℕ}
    (hx : x ∈ metList md) : ∃ b ∈ R.bs, bsites x.1 = bsites b ∧ bcode x.1 = bcode b := by
  obtain ⟨b, hb, h⟩ := forall₂_mem_right md.hrel x hx
  exact ⟨b, mem_bs_of_Mb md hb, h.2.1, h.2.2⟩

/-! ## The sites of the placement -/

theorem nodup_sitePairs (md : MeetData R z) : ((sitePairs md).map Prod.fst).Nodup := by
  unfold sitePairs
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
  have hM : ((metList md).flatMap fun x => pairsOf x.1.2).map Prod.fst =
      (metList md).flatMap fun x => List.ofFn x.1.2.site := by
    rw [List.map_flatMap]
    simp only [map_fst_pairsOf]
  have hF : ((freshSites R z).map fun i => (i, z i)).map Prod.fst = freshSites R z := by
    simp [List.map_map, Function.comp_def]
  rw [hM, hF, map_fst_pairsOf]
  have hmemM : ∀ i, i ∈ (metList md).flatMap (fun x => List.ofFn x.1.2.site) →
      ∃ b ∈ R.bs, i ∈ bsites b := by
    intro i hi
    obtain ⟨x, hx, hix⟩ := List.mem_flatMap.mp hi
    obtain ⟨b, hb, hs, -⟩ := metList_sites md hx
    refine ⟨b, hb, ?_⟩
    rw [← hs, mem_bsites_iff]
    exact List.mem_ofFn.mp hix
  refine ⟨⟨List.nodup_ofFn.mpr R.emb.inj, ?_, ?_⟩, nodup_freshSites, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun x _ => List.nodup_ofFn.mpr x.1.2.inj, ?_⟩
    refine (pairwise_metList md).imp fun {x y} h => ?_
    intro i hix hiy
    have h1 : i ∈ bsites x.1 := (mem_bsites_iff _ _).mpr (List.mem_ofFn.mp hix)
    have h2 : i ∈ bsites y.1 := (mem_bsites_iff _ _).mpr (List.mem_ofFn.mp hiy)
    exact Finset.disjoint_left.mp h h1 h2
  · intro a ha b hb hab
    subst hab
    obtain ⟨b', hb', hib⟩ := hmemM a hb
    have : a ∈ embSites R.emb := by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.disjoint_left.mp (R.hdisj' b' hb') this hib
  · intro a ha b hb hab
    subst hab
    have hf := (mem_freshSites.mp hb).1
    apply hf
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · obtain ⟨b', hb', hib⟩ := hmemM a ha
      exact Finset.mem_union_right _ (mem_blockSites.mpr ⟨b', hb', hib⟩)

theorem ne_sitePairs (md : MeetData R z) : ∀ q ∈ sitePairs md, q.2 ≠ 0 := by
  intro q hq
  unfold sitePairs at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, rfl⟩ := mem_pairsOf hq
      exact R.emb.scale_ne j
    · obtain ⟨x, -, hqx⟩ := List.mem_flatMap.mp hq
      obtain ⟨j, rfl⟩ := mem_pairsOf hqx
      exact x.1.2.scale_ne j
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact (mem_freshSites.mp hi).2

/-- The embedding of the placement's standard sites. -/
noncomputable def embOf (md : MeetData R z) : Embed (sitePairs md).length ι :=
  ofList (sitePairs md) (nodup_sitePairs md) (ne_sitePairs md)

theorem length_sitePairs (md : MeetData R z) :
    (sitePairs md).length = sumN dd.dims + ((metList md).map fun x => x.1.1.size).sum +
      (freshSites R z).length := by
  simp [sitePairs, length_pairsOf]
  omega

theorem mem_sitePairs (md : MeetData R z) (i : ι) :
    i ∈ (sitePairs md).map Prod.fst ↔ i ∈ embSites R.emb ∨
      (∃ x ∈ metList md, i ∈ bsites x.1) ∨ i ∈ freshSites R z := by
  unfold sitePairs
  simp only [List.map_append, List.mem_append, map_fst_pairsOf, List.mem_ofFn, List.map_flatMap,
    List.mem_flatMap, List.map_map, Function.comp_def, List.map_id']
  rw [embSites, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, mem_bsites_iff]
  constructor
  · rintro ((h | ⟨x, hx, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨x, hx, h⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨x, hx, h⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨x, hx, h⟩)
    · exact Or.inr h

theorem embOf_range (md : MeetData R z) (i : ι) :
    (∃ j, (embOf md).site j = i) ↔ i ∈ embSites R.emb ∨
      (∃ x ∈ metList md, i ∈ bsites x.1) ∨ i ∈ freshSites R z := by
  rw [embOf, ofList_range, mem_sitePairs]

theorem getElem_zero_of_eq {α : Type*} (l A B : List α) (h : 0 < l.length) (hA : 0 < A.length)
    (hl : l = A ++ B) : l[0] = A[0] := by
  subst hl
  exact List.getElem_append_left hA

theorem embOf_site_zero (md : MeetData R z) (h : 0 < (sitePairs md).length) :
    (embOf md).site ⟨0, h⟩ = root := by
  refine Eq.trans ?_ R.hroot
  show (sitePairs md)[0].1 = _
  have h0 := R.h0
  rw [getElem_zero_of_eq (sitePairs md) (pairsOf R.emb) _ h (by rw [length_pairsOf]; exact h0)
    (by unfold sitePairs; rw [List.append_assoc])]
  simp [pairsOf]

/-- The sites of the placement avoid the blocks left. -/
theorem embOf_disjoint (md : MeetData R z) {b : Σ t : BlockType, Embed t.size ι}
    (hb : b ∈ leftList md) (j) : (embOf md).site j ∉ bsites b := by
  intro hj
  have hr := (embOf_range md _).mp ⟨j, rfl⟩
  have hbR := mem_bs_of_left md hb
  rcases hr with h | ⟨x, hx, h⟩ | h
  · exact Finset.disjoint_left.mp (R.hdisj' b hbR) h hj
  · obtain ⟨b', hb', h'⟩ := forall₂_mem_right md.hrel x hx
    rw [h'.2.1] at h
    have hp := List.pairwise_append.mp (pairwise_Mb md)
    exact Finset.disjoint_left.mp (hp.2.2 b' hb' b hb) h hj
  · exact (mem_freshSites.mp h).1 (Finset.mem_union_right _ (mem_blockSites.mpr ⟨b, hbR, hj⟩))

/-- The sites of the placement and of the blocks left fit. -/
theorem card_le (md : MeetData R z) :
    (sitePairs md).length + ((leftList md).map fun b => b.1.size).sum ≤ Fintype.card ι := by
  have hpair := (List.pairwise_append.mp (pairwise_Mb md)).2.1
  have h1 : ((sitePairs md).map Prod.fst).toFinset.card = (sitePairs md).length := by
    rw [List.toFinset_card_of_nodup (nodup_sitePairs md), List.length_map]
  have h2 := card_blockSites (leftList md) hpair
  have hd : Disjoint ((sitePairs md).map Prod.fst).toFinset (blockSites (leftList md)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [List.mem_toFinset] at hi
    obtain ⟨j, hj⟩ := (ofList_range _ (nodup_sitePairs md) (ne_sitePairs md) i).mpr hi
    obtain ⟨b, hb, hib⟩ := mem_blockSites.mp hi'
    rw [← hj] at hib
    exact embOf_disjoint md hb j hib
  have := Finset.card_le_univ (((sitePairs md).map Prod.fst).toFinset ∪ blockSites (leftList md))
  rw [Finset.card_union_of_disjoint hd, h1, h2] at this
  exact this

end TreeAux

end Bound27
