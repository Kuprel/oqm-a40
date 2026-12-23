import Bound27.TreeAux7

/-!
# Helpers for `Tree.lean`: the top of a tree

* `topReal`: the root alone, with the blocks as marks, is a realized node (design `topData`:
  one site, no rows);
* `noSix_sound`, `noSix_w6_sound`: the top's systems with the exclusion `no6` bound every
  code with no weight-six word through the root.
-/

namespace Bound27
open Theory.HermitianCode Check Design DesignAux LayoutAux

namespace TreeAux
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-! ## Marks -/

theorem forall₂_append_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {l : List β}, List.Forall₂ R (l₁ ++ l₂) l →
      ∃ m₁ m₂, l = m₁ ++ m₂ ∧ List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂
  | [], _, l, h => ⟨[], l, rfl, List.Forall₂.nil, h⟩
  | _ :: _, _, _ :: _, List.Forall₂.cons h1 h2 => by
    obtain ⟨m₁, m₂, rfl, h3, h4⟩ := forall₂_append_left h2
    exact ⟨_ :: m₁, m₂, rfl, List.Forall₂.cons h1 h3, h4⟩

/-- The weights on the marks add up to the weight on the blocks. -/
theorem sum_marks (others : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι))
    (htypes : bs.map (·.1) = others.flatMap Mark.blocks)
    (hdisj : bs.Pairwise fun a b => Disjoint (bsites a) (bsites b)) (x : ι → Letter) :
    ((markSites others bs).map fun S => wtOn S x).sum = wtOn (blockSites bs) x := by
  obtain ⟨cs, rfl, -, hms⟩ := exists_chunks others bs htypes
  rw [hms, List.map_map, wtOn_blockSites_flatten cs hdisj x]
  rfl

theorem zero_of_marks (others : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι))
    (htypes : bs.map (·.1) = others.flatMap Mark.blocks)
    (hdisj : bs.Pairwise fun a b => Disjoint (bsites a) (bsites b)) {x : ι → Letter}
    (h : ∀ a ∈ (markSites others bs).map (fun S => wtOn S x), a = 0) :
    ∀ b ∈ bs, ∀ i ∈ bsites b, x i = 0 := by
  have h0 : wtOn (blockSites bs) x = 0 := by
    rw [← sum_marks others bs htypes hdisj x]
    exact List.sum_eq_zero h
  intro b hb i hi
  by_contra hxi
  have : i ∈ (blockSites bs).filter fun i => x i ≠ 0 :=
    Finset.mem_filter.mpr ⟨mem_blockSites.mpr ⟨b, hb, hi⟩, hxi⟩
  unfold wtOn at h0
  rw [Finset.card_eq_zero] at h0
  rw [h0] at this
  simp at this

/-! ## The top node -/

/-- The design of the top: the root alone. -/
def topData : Data := ⟨[1], [], [], []⟩

theorem sumN_topData : sumN topData.dims = 1 := rfl

/-- The root alone. -/
def topEmb (root : ι) : Embed (sumN topData.dims) ι where
  site := fun _ => root
  inj := fun a b _ => Fin.ext (by
    have ha := a.isLt
    have hb := b.isLt
    simp only [sumN_topData] at ha hb
    omega)
  scale := fun _ => 1
  scale_ne := fun _ => one_ne_zero

/-- **The top is realized**, with the blocks in the order of the top's marks. -/
theorem topReal (F : BlockFamily D) (root : ι) (hroot : ∀ b ∈ F.blocks, root ∉ bsites b)
    (others : List Mark) (bs : List (Σ t : BlockType, Embed t.size ι)) (hbs : bs.Perm F.blocks)
    (htypes : bs.map (·.1) = others.flatMap Mark.blocks) :
    ∃ R : NodeReal F root topData others, R.bs = bs := by
  refine ⟨{ emb := topEmb root
            h0 := by rw [sumN_topData]; norm_num
            hroot := rfl
            hle := ?_
            bs := bs
            hbs := fun b hb => hbs.mem_iff.mp hb
            htypes := htypes
            hdisj := (hbs.pairwise_iff (fun h => h.symm)).mpr F.disjoint
            hdisj' := ?_
            hcover := fun b hb => Or.inl (hbs.mem_iff.mpr hb) }, rfl⟩
  · rw [DesignProof.code_eq_spanV]
    exact image_spanV_le _ _ (by simp [topData])
  · intro b hb
    rw [Finset.disjoint_left]
    intro i hi hib
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
    exact hroot b (hbs.mem_iff.mp hb) hib

/-! ## The systems with no weight-six word through the root -/

/-- The root's part and the marks' parts at the top. -/
theorem exists_top_parts (hD : SelfDual D) (F : BlockFamily D) (root : ι)
    (hroot : ∀ b ∈ F.blocks, root ∉ bsites b) {p0 : Part} (hp0 : singlePartOK p0 = true)
    {others : List Mark} {ps : List Part}
    (hps : List.Forall₂ (fun m p => m.partOK false p = true) others ps)
    (hblk : ∀ m ∈ others, m.isBlocks = true) {bs : List (Σ t : BlockType, Embed t.size ι)}
    (hbs : bs.Perm F.blocks) (htypes : bs.map (·.1) = others.flatMap Mark.blocks) :
    ∃ P : List (Σ p : Part, LocalPart D p), P.map Sigma.fst = p0 :: ps ∧
      P.Pairwise (fun a b => Disjoint a.2.sites b.2.sites) ∧
      (∃ h : 0 < P.length, root ∈ (P.get ⟨0, h⟩).2.sites ∧ (P.get ⟨0, h⟩).2.grp root = 0) ∧
      (∀ x, ∃ l, FilterAux.gwL P x = wtOn {root} x :: l) ∧
      (∀ i, i ∈ sitesU P ↔ i = root ∨ ∃ b ∈ F.blocks, i ∈ bsites b) ∧
      (∀ b ∈ F.blocks, bcode b ≤ DecompAux.subL P) := by
  obtain ⟨P0, hs0, hg0⟩ := exists_singlePart (D := D) root hp0
  have hF2 : List.Forall₂ (fun m p => m.isBlocks = true ∧ m.partOK false p = true) others ps := by
    rw [List.forall₂_iff_zip] at hps ⊢
    exact ⟨hps.1, fun {a b} hab => ⟨hblk a (List.of_mem_zip hab).1, hps.2 hab⟩⟩
  have hpair : bs.Pairwise fun a b => Disjoint (bsites a) (bsites b) :=
    (hbs.pairwise_iff (fun h => h.symm)).mpr F.disjoint
  obtain ⟨Q, hQfst, hQdisj, -, hQsites, hQsub⟩ :=
    exists_markedParts hD F others ps bs hF2 htypes (fun b hb => hbs.mem_iff.mp hb) hpair
  have hdims := (singlePartOK_spec hp0).1
  refine ⟨⟨p0, P0⟩ :: Q, by simp [hQfst], ?_,
    ⟨by simp, show root ∈ P0.sites by rw [hs0]; exact Finset.mem_singleton_self _, hg0⟩, ?_, ?_, ?_⟩
  · refine List.Pairwise.cons ?_ hQdisj
    intro q hq
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [hs0, Finset.mem_singleton] at hi
    subst hi
    obtain ⟨b, hb, hib⟩ := (hQsites _).mp (mem_sitesU.mpr ⟨q, hq, hi'⟩)
    exact hroot b (hbs.mem_iff.mp hb) hib
  · intro x
    refine ⟨wtOn (P0.sites.filter (P0.grp · = 1)) x :: FilterAux.gwL Q x, ?_⟩
    rw [FilterAux.gwL_cons]
    show localProfile P0.sites P0.grp p0.dims.length x ++ _ = _
    rw [hdims]
    have h1 : P0.sites.filter (P0.grp · = 0) = {root} := by
      rw [hs0, Finset.filter_singleton, if_pos hg0]
    simp [localProfile, List.range_succ, h1]
  · intro i
    show i ∈ P0.sites ∪ sitesU Q ↔ _
    rw [Finset.mem_union, hQsites, hs0, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨b, hb, hib⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, hbs.mem_iff.mp hb, hib⟩
    · rintro (h | ⟨b, hb, hib⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, hbs.mem_iff.mpr hb, hib⟩
  · intro b hb
    refine (hQsub b (hbs.mem_iff.mpr hb)).trans ?_
    rw [DecompAux.subL_cons]
    exact le_sup_right

/-- The exclusion `no6` holds when no weight-six word is nonzero at the root. -/
theorem no6_absurd (P : List (Σ p : Part, LocalPart D p)) (root : ι)
    (hhead : ∀ x, ∃ l, FilterAux.gwL P x = wtOn {root} x :: l)
    (hno : ∀ x ∈ D, weight x = 6 → x root = 0) {x : ι → Letter} (hx : x ∈ D) (r : ℕ)
    (ht : Excl.no6.test (FilterAux.gwL P x ++ [r]) = true)
    (hw : weight x = sumN (FilterAux.gwL P x) + r) : False := by
  obtain ⟨l, hl⟩ := hhead x
  simp only [Excl.test, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ht
  obtain ⟨h0, h6⟩ := ht
  rw [hl, List.cons_append, List.headD_cons] at h0
  rw [sumN_eq_sum, List.sum_append, List.sum_singleton, ← sumN_eq_sum] at h6
  have hr0 := hno x hx (by omega)
  apply h0
  simp [wtOn, hr0]

/-- A weight-six word on the unmarked sites alone. -/
theorem free6_word (P : List (Σ p : Part, LocalPart D p)) {x : ι → Letter} (r : ℕ)
    (hr : r = wtOn (Finset.univ \ sitesU P) x)
    (ht : Excl.free6.test (FilterAux.gwL P x ++ [r]) = true)
    (hw : weight x = sumN (FilterAux.gwL P x) + r) :
    weight x = 6 ∧ ∀ i ∈ sitesU P, x i = 0 := by
  simp only [Excl.test, Bool.and_eq_true, beq_iff_eq, List.getLast?_concat,
    Option.some.injEq] at ht
  obtain ⟨h6, hr6⟩ := ht
  rw [sumN_eq_sum, List.sum_append, List.sum_singleton, ← sumN_eq_sum] at h6
  refine ⟨by omega, fun i hi => ?_⟩
  apply eq_zero_of_wtOn (S := Finset.univ \ sitesU P) (by omega) i
  intro hi'
  exact (Finset.mem_sdiff.mp hi').2 hi

/-- A free weight-six word: zero at the root and on every block. -/
def FreeSix (D : Code ι) (F : BlockFamily D) (root : ι) : Prop :=
  ∃ x ∈ D, weight x = 6 ∧ x root = 0 ∧ ∀ b ∈ F.blocks, ∀ i ∈ bsites b, x i = 0

/-- **The top's system with `no6` (and `free6` when there is no free word).** -/
theorem noSix_sound [Fintype D] (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D)
    (root : ι) (hroot : ∀ b ∈ F.blocks, root ∉ bsites b) {it : ITab} (e : Entry)
    (hit : itabOK (Fintype.card ι) it = true) (hchk : checkSys it e.sys e.certs = true)
    (hN : e.sys.N = Fintype.card ι) (hok : e.ok = true)
    (others : List Mark) (hblk : ∀ m ∈ others, m.isBlocks = true)
    (bs : List (Σ t : BlockType, Embed t.size ι)) (hbs : bs.Perm F.blocks)
    (htypes : bs.map (·.1) = others.flatMap Mark.blocks)
    (hm : e.info.marks = .s1 :: others) (hmin : e.info.minimum = 6) (hcap : e.info.cap = none)
    (hexcl : e.info.excl = [(.no6, false)] ∨
      (e.info.excl = [(.no6, false), (.free6, false)] ∧ ¬ FreeSix D F root))
    (hno : ∀ x ∈ D, weight x = 6 → x root = 0) :
    ∀ sg k, k < Fintype.card ι / 2 → 0 ≤ Lcode D root (Fintype.card ι) sg k := by
  classical
  obtain ⟨p0, ps, pl, hparts, hp0, hps, hrest, hfilt, hcapN, -, hcerts⟩ := Entry.ok_spec hok hm
  obtain ⟨P, hPfst, hPdisj, hProot, hPhead, hPsites, hPsub⟩ :=
    exists_top_parts hD F root hroot hp0 hps hblk hbs htypes
  rw [hmin] at hfilt
  rw [← hN]
  refine assemble hD (by rw [hN]; exact hit) hchk hN P pl (by rw [hparts, hPfst]; rfl) hPdisj
    hProot hrest 6 _ hfilt ?_ (fun h => absurd h (by norm_num)) ?_ (Or.inl (hcapN hcap)) hcerts
  · intro x hx h0 hw
    obtain ⟨b, hb, hxb⟩ := F.complete x hx (weight_eq_four hred hx h0 hw)
    exact hPsub b hb hxb
  · intro ex hex x hx ht hw
    exfalso
    have hcases : ex = (.no6, false) ∨ (ex = (.free6, false) ∧ ¬ FreeSix D F root) := by
      rcases hexcl with h | ⟨h, hf⟩
      · rw [h, List.mem_singleton] at hex
        exact Or.inl hex
      · rw [h] at hex
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
        rcases hex with hex | hex
        · exact Or.inl hex
        · exact Or.inr ⟨hex, hf⟩
    rcases hcases with rfl | ⟨rfl, hf⟩
    · exact no6_absurd P root hPhead hno hx _ ht hw
    · obtain ⟨hw6, hz⟩ := free6_word P _ rfl ht hw
      exact hf ⟨x, hx, hw6, hz root ((hPsites root).mpr (Or.inl rfl)),
        fun b hb i hi => hz i ((hPsites i).mpr (Or.inr ⟨b, hb, hi⟩))⟩

/-- **The top's system with a free word marked.** -/
theorem noSix_w6_sound [Fintype D] (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D)
    (root : ι) (hroot : ∀ b ∈ F.blocks, root ∉ bsites b) {it : ITab} (e : Entry)
    (hit : itabOK (Fintype.card ι) it = true) (hchk : checkSys it e.sys e.certs = true)
    (hN : e.sys.N = Fintype.card ι) (hok : e.ok = true)
    (others : List Mark) (hblk : ∀ m ∈ others, m.isBlocks = true)
    (bs : List (Σ t : BlockType, Embed t.size ι)) (hbs : bs.Perm F.blocks)
    (htypes : bs.map (·.1) = others.flatMap Mark.blocks)
    (hm : e.info.marks = .s1 :: (others ++ [.w6])) (hmin : e.info.minimum = 6)
    (hcap : e.info.cap = none) (hexcl : e.info.excl = [(.no6, false)])
    (hfree : FreeSix D F root) (hno : ∀ x ∈ D, weight x = 6 → x root = 0) :
    ∀ sg k, k < Fintype.card ι / 2 → 0 ≤ Lcode D root (Fintype.card ι) sg k := by
  classical
  obtain ⟨x₀, hx₀, hw₀, hr₀, hb₀⟩ := hfree
  obtain ⟨p0, ps, pl, hparts, hp0, hps, hrest, hfilt, hcapN, -, hcerts⟩ := Entry.ok_spec hok hm
  obtain ⟨ps', pw, rfl, hps', hpw⟩ : ∃ ps' pw, ps = ps' ++ [pw] ∧
      List.Forall₂ (fun m p => m.partOK false p = true) others ps' ∧ linePartOK false pw = true := by
    obtain ⟨ps', l, rfl, hF1, hF2⟩ := forall₂_append_left hps
    cases hF2 with
    | cons h1 h2 =>
      cases h2
      exact ⟨ps', _, rfl, hF1, h1⟩
  obtain ⟨P, hPfst, hPdisj, hProot, hPhead, hPsites, hPsub⟩ :=
    exists_top_parts hD F root hroot hp0 hps' hblk hbs htypes
  obtain ⟨Pw, hPw⟩ := exists_linePart hD hx₀ hw₀ hpw
  let P' := P ++ [⟨pw, Pw⟩]
  have hPw_disj : ∀ a ∈ P, Disjoint a.2.sites Pw.sites := by
    intro a ha
    rw [Finset.disjoint_left]
    intro i hi hi'
    apply (hPw i).mp hi'
    rcases (hPsites i).mp (mem_sitesU.mpr ⟨a, ha, hi⟩) with rfl | ⟨b, hb, hib⟩
    · exact hr₀
    · exact hb₀ b hb i hib
  have hP'head : ∀ x, ∃ l, FilterAux.gwL P' x = wtOn {root} x :: l := by
    intro x
    obtain ⟨l, hl⟩ := hPhead x
    exact ⟨l ++ FilterAux.gwL [⟨pw, Pw⟩] x, by rw [FilterAux.gwL_append, hl]; rfl⟩
  have hPlen : 0 < P.length := hProot.1
  rw [hmin] at hfilt
  rw [← hN]
  refine assemble hD (by rw [hN]; exact hit) hchk hN P' pl
    (by rw [hparts, List.map_append, hPfst]; rfl) ?_ ?_ hrest 6 _ hfilt ?_
    (fun h => absurd h (by norm_num)) ?_ (Or.inl (hcapN hcap)) hcerts
  · rw [List.pairwise_append]
    refine ⟨hPdisj, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact hPw_disj a ha
  · obtain ⟨h, h1, h2⟩ := hProot
    refine ⟨by simp [P'], ?_⟩
    rw [get_zero_append P _ h]
    exact ⟨h1, h2⟩
  · intro x hx h0 hw
    obtain ⟨b, hb, hxb⟩ := F.complete x hx (weight_eq_four hred hx h0 hw)
    exact (hPsub b hb).trans (FilterAux.subL_append_le P _) hxb
  · intro ex hex x hx ht hw
    exfalso
    rw [hexcl, List.mem_singleton] at hex
    subst hex
    exact no6_absurd P' root hP'head hno hx _ ht hw

end TreeAux

end Bound27
