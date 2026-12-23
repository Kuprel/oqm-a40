import Bound27.TreeAux2
import Bound27.TreeAux3

/-!
# Helpers for `Tree.lean`: how a weight-six word through the root meets the blocks

For a realized node and a weight-six word `z` of `D` through the root, `exists_meetData`
splits the blocks of each mark into those `z` meets and the others. Each met block is
re-embedded with the same code and sites so that `z` is in normal form on it
(`normal_form`), and the met blocks of a mark are sorted by their meeting numbers in the
order of `hits` (`canon`).
-/

namespace Bound27
open Theory.HermitianCode Check Design DesignAux LayoutAux Finset

/-- The type of the blocks of a mark of blocks. -/
def Mark.btype : Mark → BlockType
  | .blk t => t
  | .merged t _ => t
  | _ => .e5

namespace TreeAux
set_option linter.unusedSectionVars false

/-- The block types with normal forms. -/
def NFT (t : BlockType) : Prop :=
  t = .d 2 ∨ t = .d 3 ∨ t = .d 4 ∨ t = .d 5 ∨ t = .e5 ∨ t = .e7

theorem blocks_eq_replicate {m : Mark} (hm : m.isBlocks = true) :
    m.blocks = List.replicate m.blocks.length m.btype := by
  cases m with
  | blk t => rfl
  | merged t k => simp [Mark.blocks, Mark.btype]
  | s1 => simp [Mark.isBlocks] at hm
  | w6 => simp [Mark.isBlocks] at hm

/-! ## Sorting by meeting numbers -/

/-- The list `l` sorted in the order of `hs`. -/
def canon (hs l : List ℕ) : List ℕ := hs.flatMap fun h => List.replicate (l.count h) h

theorem count_canon : ∀ (hs : List ℕ), hs.Nodup → ∀ (l : List ℕ) (a : ℕ),
    (canon hs l).count a = if a ∈ hs then l.count a else 0
  | [], _, l, a => by simp [canon]
  | h :: hs, hnd, l, a => by
    have ih := count_canon hs (List.nodup_cons.mp hnd).2 l a
    simp only [canon, List.flatMap_cons, List.count_append] at ih ⊢
    rw [ih, List.count_replicate]
    by_cases hha : h = a
    · subst hha
      simp [(List.nodup_cons.mp hnd).1]
    · have : (h == a) = false := by simpa using hha
      rw [this]
      simp only [Bool.false_eq_true, if_false, zero_add, List.mem_cons]
      by_cases ha : a ∈ hs
      · simp [ha]
      · simp [ha, Ne.symm hha]

theorem canon_perm (hs : List ℕ) (hnd : hs.Nodup) (l : List ℕ) (hl : ∀ a ∈ l, a ∈ hs) :
    (canon hs l).Perm l := by
  rw [List.perm_iff_count]
  intro a
  rw [count_canon hs hnd]
  split_ifs with ha
  · rfl
  · exact (List.count_eq_zero_of_not_mem fun h => ha (hl a h)).symm

theorem canon_congr (hs : List ℕ) {l l' : List ℕ} (h : l.Perm l') : canon hs l = canon hs l' := by
  unfold canon
  congr 1
  funext a
  rw [h.count_eq]

theorem exists_sorted {α : Type*} (L : List α) (f : α → ℕ) (hs : List ℕ) (hnd : hs.Nodup)
    (hL : ∀ a ∈ L, f a ∈ hs) : ∃ L' : List α, L'.Perm L ∧ L'.map f = canon hs (L.map f) := by
  have hp : (canon hs (L.map f)).Perm (L.map f) := canon_perm hs hnd _ (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hL b hb)
  obtain ⟨B, C, hB, hBC⟩ := exists_pick f _ L hp.subperm
  have hlen := hBC.length_eq
  have hBl : B.length = L.length := by
    have := congrArg List.length hB
    rw [List.length_map, hp.length_eq, List.length_map] at this
    exact this
  have hC : C = [] := by
    rw [List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hC
  rw [List.append_nil] at hBC
  exact ⟨B, hBC, hB⟩

/-! ## Lists -/

theorem exists_lift {α β : Type*} (P : α → β → Prop) :
    ∀ (L : List α), (∀ a ∈ L, ∃ b, P a b) →
      ∃ Z : List (α × β), Z.map Prod.fst = L ∧ ∀ q ∈ Z, P q.1 q.2
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: L, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨Z, hZ, hZP⟩ := exists_lift P L fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨(a, b) :: Z, by rw [List.map_cons, hZ], ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb
    · exact hZP q hq

theorem perm_four {α : Type*} (a b c d : List α) : ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  have h : (b ++ (c ++ d)).Perm (c ++ (b ++ d)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right d
  simpa only [List.append_assoc] using h.append_left a

theorem forall₂_append {α β : Type*} {R : α → β → Prop} :
    ∀ {a b : List α} {c d : List β}, List.Forall₂ R a c → List.Forall₂ R b d →
      List.Forall₂ R (a ++ b) (c ++ d)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, List.Forall₂.cons h1 h2, h => List.Forall₂.cons h1 (forall₂_append h2 h)

/-! ## Weights on blocks -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

theorem wtOn_blockSites (B : List (Σ t : BlockType, Embed t.size ι))
    (h : B.Pairwise fun a b => Disjoint (bsites a) (bsites b)) (x : ι → Letter) :
    wtOn (blockSites B) x = (B.map fun b => wtOn (bsites b) x).sum := by
  induction B with
  | nil => simp [blockSites, wtOn]
  | cons b B ih =>
    rw [List.pairwise_cons] at h
    have hd : Disjoint (bsites b) (blockSites B) := by
      rw [Finset.disjoint_right]
      intro i hi hib
      obtain ⟨b', hb', hib'⟩ := mem_blockSites.mp hi
      exact Finset.disjoint_left.mp (h.1 b' hb') hib hib'
    show wtOn (bsites b ∪ blockSites B) x = _
    rw [wtOn_union hd, ih h.2, List.map_cons, List.sum_cons]

/-- On a block in normal form the weight is the meeting number. -/
theorem wtOn_nf (x : (Σ t : BlockType, Embed t.size ι) × ℕ) (hx : x.2 ∈ hits x.1.1)
    {z : ι → Letter} (hz : ∀ j : Fin x.1.1.size, z (x.1.2.site j) = x.1.2.scale j * L4 ((rep x.1.1 x.2).getD j 0)) :
    wtOn (bsites x.1) z = x.2 := by
  obtain ⟨hlen, hlt, hcard⟩ := rep_facts x.1.1 x.2 hx
  have h1 : wtOn (bsites x.1) z = (Finset.univ.filter fun j => z (x.1.2.site j) ≠ 0).card :=
    wtOn_embSites x.1.2 z
  rw [h1, ← hcard]
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [hz j, ne_eq, mul_eq_zero, not_or, ← ne_eq, ← ne_eq]
  have hj : (rep x.1.1 x.2).getD j 0 < 4 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (rep x.1.1 x.2)[j.val]? with
    | none => simp
    | some b => exact hlt b (List.mem_of_getElem? h)
  rw [L4_ne_zero hj]
  exact ⟨fun h => h.2, fun h => ⟨x.1.2.scale_ne j, h⟩⟩

/-! ## The meeting data -/

/-- The relation of a block and its re-embedding. -/
def Rel (b : Σ t : BlockType, Embed t.size ι) (x : (Σ t : BlockType, Embed t.size ι) × ℕ) : Prop :=
  x.1.1 = b.1 ∧ bsites x.1 = bsites b ∧ bcode x.1 = bcode b

/-- The conditions on the met and unmet blocks of a mark. -/
def MarkOK (m : Mark) (q : List ((Σ t : BlockType, Embed t.size ι) × ℕ) ×
    List (Σ t : BlockType, Embed t.size ι)) : Prop :=
  (∀ x ∈ q.1, x.1.1 = m.btype ∧ x.2 ∈ hits m.btype) ∧
  q.1.map (·.2) = canon (hits m.btype) (q.1.map (·.2)) ∧ q.1.length ≤ m.blocks.length ∧
  q.2.map (·.1) = List.replicate (m.blocks.length - q.1.length) m.btype

/-- How `z` meets the blocks of the node: for each mark its met blocks, re-embedded and
sorted, with their meeting numbers, and its other blocks. -/
structure MeetData {F : BlockFamily D} {root : ι} {dd : Data} {others : List Mark}
    (R : NodeReal F root dd others) (z : ι → Letter) where
  parts : List (List ((Σ t : BlockType, Embed t.size ι) × ℕ) ×
    List (Σ t : BlockType, Embed t.size ι))
  hparts : List.Forall₂ MarkOK others parts
  hwts : parts.map (fun q => (q.1.map (·.2)).sum) = (markSites others R.bs).map (fun S => wtOn S z)
  Mb : List (Σ t : BlockType, Embed t.size ι)
  hperm : (Mb ++ (parts.map (·.2)).flatten).Perm R.bs
  hrel : List.Forall₂ Rel Mb (parts.map (·.1)).flatten
  hnf : ∀ x ∈ (parts.map (·.1)).flatten, ∀ j : Fin x.1.1.size,
    z (x.1.2.site j) = x.1.2.scale j * L4 ((rep x.1.1 x.2).getD j 0)
  hunmet : ∀ b ∈ (parts.map (·.2)).flatten, ∀ i ∈ bsites b, z i = 0

theorem exists_chunkMeet (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    (hroot : ∀ b ∈ F.blocks, root ∉ bsites b) {z : ι → Letter} (hz : z ∈ D) (hw : weight z = 6)
    (hr : z root ≠ 0) (m : Mark) (hm : m.isBlocks = true) (hnft : NFT m.btype)
    (B : List (Σ t : BlockType, Embed t.size ι)) (hB : B.map (·.1) = m.blocks)
    (hBF : ∀ b ∈ B, b ∈ F.blocks) (hBd : B.Pairwise fun a b => Disjoint (bsites a) (bsites b)) :
    ∃ (q : List ((Σ t : BlockType, Embed t.size ι) × ℕ) × List (Σ t : BlockType, Embed t.size ι))
      (Mb : List (Σ t : BlockType, Embed t.size ι)),
      MarkOK m q ∧ (q.1.map (·.2)).sum = wtOn (blockSites B) z ∧ (Mb ++ q.2).Perm B ∧
      List.Forall₂ Rel Mb q.1 ∧
      (∀ x ∈ q.1, ∀ j : Fin x.1.1.size, z (x.1.2.site j) = x.1.2.scale j * L4 ((rep x.1.1 x.2).getD j 0)) ∧
      ∀ b ∈ q.2, ∀ i ∈ bsites b, z i = 0 := by
  classical
  have htype : ∀ b ∈ B, b.1 = m.btype := by
    intro b hb
    have h1 : b.1 ∈ m.blocks := hB ▸ List.mem_map_of_mem hb
    rw [blocks_eq_replicate hm] at h1
    exact List.eq_of_mem_replicate h1
  let meets : (Σ t : BlockType, Embed t.size ι) → Bool := fun b => decide (∃ i ∈ bsites b, z i ≠ 0)
  let met := B.filter meets
  let unmet := B.filter fun b => !meets b
  have hsplit : (met ++ unmet).Perm B := List.filter_append_perm meets B
  -- normal forms on the met blocks
  let P : (Σ t : BlockType, Embed t.size ι) → (Σ t : BlockType, Embed t.size ι) × ℕ → Prop :=
    fun b x => Rel b x ∧ x.2 ∈ hits x.1.1 ∧
      ∀ j : Fin x.1.1.size, z (x.1.2.site j) = x.1.2.scale j * L4 ((rep x.1.1 x.2).getD j 0)
  have hex : ∀ b ∈ met, ∃ x, P b x := by
    intro b hb
    obtain ⟨hbB, hbm⟩ := List.mem_filter.mp hb
    have hmeet : ∃ i ∈ bsites b, z i ≠ 0 := of_decide_eq_true hbm
    have hbt : b.1 = .d 2 ∨ b.1 = .d 3 ∨ b.1 = .d 4 ∨ b.1 = .d 5 ∨ b.1 = .e5 ∨ b.1 = .e7 := by
      rw [htype b hbB]; exact hnft
    obtain ⟨h, hh, e', him, hsites, hnf⟩ :=
      normal_form hD hred F root hroot (hBF b hbB) hbt hz hw hr hmeet
    exact ⟨(⟨b.1, e'⟩, h), ⟨rfl, hsites, him⟩, hh, hnf⟩
  obtain ⟨Z, hZ, hZP⟩ := exists_lift P met hex
  have hZh : ∀ q ∈ Z, q.2.2 ∈ hits m.btype := by
    intro q hq
    have h1 := (hZP q hq).2.1
    rw [(hZP q hq).1.1] at h1
    have hq1 : q.1 ∈ met := hZ ▸ List.mem_map_of_mem hq
    rwa [htype q.1 (List.mem_filter.mp hq1).1] at h1
  obtain ⟨Z', hZ'Z, hZ'map⟩ := exists_sorted Z (fun q => q.2.2) (hits m.btype)
    (hits_nodup _) hZh
  refine ⟨(Z'.map Prod.snd, unmet), Z'.map Prod.fst, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hqZ := hZ'Z.mem_iff.mp hq
    refine ⟨?_, hZh q hqZ⟩
    rw [(hZP q hqZ).1.1]
    have hq1 : q.1 ∈ met := hZ ▸ List.mem_map_of_mem hqZ
    exact htype q.1 (List.mem_filter.mp hq1).1
  · show (Z'.map Prod.snd).map (·.2) = canon (hits m.btype) ((Z'.map Prod.snd).map (·.2))
    rw [List.map_map]
    show Z'.map (fun q => q.2.2) = canon (hits m.btype) (Z'.map fun q => q.2.2)
    rw [hZ'map]
    exact (canon_congr _ (canon_perm _ (hits_nodup _) _ (fun a ha => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha; exact hZh q hq))).symm
  · show (Z'.map Prod.snd).length ≤ m.blocks.length
    rw [List.length_map, hZ'Z.length_eq, ← List.length_map (f := Prod.fst), hZ, ← hB,
      List.length_map]
    exact List.length_filter_le _ _
  · show unmet.map (·.1) = List.replicate (m.blocks.length - (Z'.map Prod.snd).length) m.btype
    rw [List.eq_replicate_iff]
    refine ⟨?_, ?_⟩
    · have h1 := hsplit.length_eq
      rw [List.length_append] at h1
      rw [List.length_map, List.length_map, hZ'Z.length_eq, ← List.length_map (f := Prod.fst), hZ,
        ← hB, List.length_map]
      omega
    · intro t ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      exact htype b (List.mem_filter.mp hb).1
  · -- the weight on the mark
    rw [wtOn_blockSites B hBd, ← (hsplit.map _).sum_eq, List.map_append, List.sum_append]
    have hun : (unmet.map fun b => wtOn (bsites b) z).sum = 0 := by
      refine List.sum_eq_zero fun a ha => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hnm : ¬ ∃ i ∈ bsites b, z i ≠ 0 := by
        have := (List.mem_filter.mp hb).2
        simpa [meets] using this
      push Not at hnm
      unfold wtOn
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hzi
      exact hzi (hnm i hi)
    rw [hun, add_zero, List.map_map, ← hZ, List.map_map, ← (hZ'Z.map _).sum_eq]
    congr 1
    apply List.map_congr_left
    intro q hq
    have hqZ := hZ'Z.mem_iff.mp hq
    obtain ⟨⟨h1, h2, -⟩, hh, hnf⟩ := hZP q hqZ
    show q.2.2 = wtOn (bsites q.1) z
    rw [← h2]
    exact (wtOn_nf q.2 hh hnf).symm
  · show (Z'.map Prod.fst ++ unmet).Perm B
    refine List.Perm.trans ?_ hsplit
    refine List.Perm.append_right _ ?_
    rw [← hZ]
    exact hZ'Z.map _
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro q hq
    exact (hZP q (hZ'Z.mem_iff.mp hq)).1
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact (hZP q (hZ'Z.mem_iff.mp hq)).2.2
  · intro b hb i hi
    have hnm : ¬ ∃ i ∈ bsites b, z i ≠ 0 := by
      have := (List.mem_filter.mp hb).2
      simpa [meets] using this
    push Not at hnm
    exact hnm i hi

/-- **The meeting data of a weight-six word through the root.** -/
theorem exists_meetData (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    (hroot : ∀ b ∈ F.blocks, root ∉ bsites b) {dd : Data} {others : List Mark}
    (R : NodeReal F root dd others) (hnfm : ∀ m ∈ others, m.isBlocks = true ∧ NFT m.btype)
    {z : ι → Letter} (hz : z ∈ D) (hw : weight z = 6) (hr : z root ≠ 0) :
    Nonempty (MeetData R z) := by
  obtain ⟨cs, hcs, hF, hms⟩ := exists_chunks others R.bs R.htypes
  have hbsF := R.hbs
  have hbsd := R.hdisj
  rw [hcs] at hbsF hbsd
  -- the chunks one by one
  have key : ∀ (ms : List Mark) (cs : List (List (Σ t : BlockType, Embed t.size ι))),
      List.Forall₂ (fun m B => B.map (·.1) = m.blocks) ms cs →
      (∀ m ∈ ms, m.isBlocks = true ∧ NFT m.btype) →
      (∀ b ∈ cs.flatten, b ∈ F.blocks) →
      cs.flatten.Pairwise (fun a b => Disjoint (bsites a) (bsites b)) →
      ∃ (parts : List (List ((Σ t : BlockType, Embed t.size ι) × ℕ) ×
          List (Σ t : BlockType, Embed t.size ι)))
        (Mb : List (Σ t : BlockType, Embed t.size ι)),
        List.Forall₂ MarkOK ms parts ∧
        parts.map (fun q => (q.1.map (·.2)).sum) = cs.map (fun B => wtOn (blockSites B) z) ∧
        (Mb ++ (parts.map (·.2)).flatten).Perm cs.flatten ∧
        List.Forall₂ Rel Mb (parts.map (·.1)).flatten ∧
        (∀ x ∈ (parts.map (·.1)).flatten, ∀ j : Fin x.1.1.size,
          z (x.1.2.site j) = x.1.2.scale j * L4 ((rep x.1.1 x.2).getD j 0)) ∧
        ∀ b ∈ (parts.map (·.2)).flatten, ∀ i ∈ bsites b, z i = 0 := by
    intro ms cs hF2
    induction hF2 with
    | nil => exact fun _ _ _ => ⟨[], [], List.Forall₂.nil, rfl, by simp, List.Forall₂.nil,
        by simp, by simp⟩
    | @cons m B ms cs hmB _ ih =>
      intro hnf hcF hcd
      rw [List.flatten_cons] at hcF hcd
      obtain ⟨q, Mb₀, hq, hqw, hqp, hqr, hqnf, hqun⟩ :=
        exists_chunkMeet hD hred F root hroot hz hw hr m (hnf m List.mem_cons_self).1
          (hnf m List.mem_cons_self).2 B hmB (fun b hb => hcF b (List.mem_append_left _ hb))
          (List.pairwise_append.mp hcd).1
      obtain ⟨parts, Mb, hp, hpw, hpp, hpr, hpnf, hpun⟩ :=
        ih (fun m' hm' => hnf m' (List.mem_cons_of_mem _ hm'))
          (fun b hb => hcF b (List.mem_append_right _ hb)) (List.pairwise_append.mp hcd).2.1
      refine ⟨q :: parts, Mb₀ ++ Mb, List.Forall₂.cons hq hp, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, hqw, hpw]
      · rw [List.map_cons, List.flatten_cons, List.flatten_cons]
        exact (perm_four _ _ _ _).trans (hqp.append hpp)
      · rw [List.map_cons, List.flatten_cons]
        exact forall₂_append hqr hpr
      · intro x hx j
        rw [List.map_cons, List.flatten_cons] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hqnf x hx j
        · exact hpnf x hx j
      · intro b hb i hi
        rw [List.map_cons, List.flatten_cons] at hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hqun b hb i hi
        · exact hpun b hb i hi
  obtain ⟨parts, Mb, hp, hpw, hpp, hpr, hpnf, hpun⟩ := key others cs hF hnfm hbsF hbsd
  refine ⟨⟨parts, hp, ?_, Mb, hcs ▸ hpp, hpr, hpnf, hpun⟩⟩
  rw [hpw, hms, List.map_map]
  rfl

end TreeAux

end Bound27
