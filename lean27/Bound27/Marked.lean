import Bound27.Layout
import Bound27.Design

/-!
# Systems with a design at the root and every block marked

The nodes of the case trees for a root in no tetrad at 26 and 28 sites have this
form: the root's part is a design (`w6` too: dims `[1, 5]` with the all-one row),
the other parts are blocks or merged blocks of the code, the last part is the
unmarked sites, minimum six, and exclusions.

`marked_sound` turns such a system into `L_{s,k} ≥ 0` for every code realizing
the node (`NodeReal`), given that the excluded kinds of words behave as stated,
expressed with `gwOf` (the weights of a word on the system's groups).
-/

namespace Bound27
open Theory.HermitianCode Check

/-- A system whose root part is a design's (any design with the same groups and coset
profiles: `shapeOK` and `repsOK` against the root part). -/
structure DMeta where
  others : List Mark
  minimum : ℕ
  excl : List (Excl × Bool)

structure DEntry where
  info : DMeta
  sys : Sys
  certs : List Cert

/-- The parts are the root part, the other marks and the unmarked sites; no cap; every
target certified. Must be decidable quickly by the kernel. -/
def DEntry.ok (e : DEntry) : Bool :=
  match e.sys.parts.head? with
  | none => false
  | some p₀ =>
    let used := sumN p₀.dims + (e.info.others.map Mark.size).sum
    e.sys.parts.length == e.info.others.length + 2 &&
    ((e.info.others.zip e.sys.parts.tail).all fun x => x.1.isBlocks && x.1.partOK false x.2) &&
    decide (used ≤ e.sys.N) &&
    (e.sys.parts.getLast?.any fun p => restPartOK (e.sys.N - used) p) &&
    filterOK e.info.minimum e.info.excl e.sys && e.sys.capTerms.isEmpty &&
    ((List.range (e.sys.N / 2)).all fun k => [true, false].all fun sg =>
      e.certs.any fun c => c.sign == sg && c.k == k)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-- The sites of each non-root mark: consecutive blocks of `bs`, `m` of them for a merged
mark of `m` blocks. -/
def markSites : List Mark → List (Σ t : BlockType, Embed t.size ι) → List (Finset ι)
  | [], _ => []
  | m :: ms, bs => ((bs.take m.blocks.length).foldr (fun b S => bsites b ∪ S) ∅) ::
      markSites ms (bs.drop m.blocks.length)

/-- The design's sites. -/
def embSites {n : ℕ} (emb : Embed n ι) : Finset ι := Finset.univ.image emb.site

/-- The weights of `x` on the system's groups: the design's groups, one group per
other mark, then the unmarked sites. -/
noncomputable def gwOf {n : ℕ} (emb : Embed n ι) (dims : List ℕ) (others : List Mark)
    (bs : List (Σ t : BlockType, Embed t.size ι)) (x : ι → Letter) : List ℕ := by
  classical
  let marked := embSites emb ∪ bs.foldr (fun b S => bsites b ∪ S) ∅
  exact (List.range dims.length).map (fun g =>
      wtOn (Finset.univ.filter fun i => i ∈ embSites emb ∧ embGrp emb dims i = g) x) ++
    (markSites others bs).map (fun S => wtOn S x) ++ [wtOn markedᶜ x]

/-- The marked subcode: the design's image and the blocks' codes. -/
noncomputable def markedSub {n : ℕ} (emb : Embed n ι) (U : Code (Fin n))
    (bs : List (Σ t : BlockType, Embed t.size ι)) : Code ι :=
  emb.image U ⊔ bs.foldr (fun b V => bcode b ⊔ V) ⊥

/-- A node of a case tree realized in `D`: the design sits at the root with its image in
`D`, the other marks are blocks of `F` in order, and every block of `F` is one of them or
has its code in the design's image. -/
structure NodeReal (F : BlockFamily D) (root : ι) (dd : Design.Data) (others : List Mark) where
  emb : Embed (sumN dd.dims) ι
  h0 : 0 < sumN dd.dims
  hroot : emb.site ⟨0, h0⟩ = root
  hle : emb.image dd.code ≤ D
  bs : List (Σ t : BlockType, Embed t.size ι)
  hbs : ∀ b ∈ bs, b ∈ F.blocks
  htypes : bs.map (·.1) = others.flatMap Mark.blocks
  hdisj : bs.Pairwise fun a b => Disjoint (bsites a) (bsites b)
  hdisj' : ∀ b ∈ bs, Disjoint (embSites emb) (bsites b)
  hcover : ∀ b ∈ F.blocks, b ∈ bs ∨ bcode b ≤ emb.image dd.code

open LayoutAux

/-! ## Helpers -/

omit [Fintype ι] [DecidableEq ι] in
theorem localProfile_one (S : Finset ι) (grp : ι → ℕ) {n : ℕ} (hn : n = 1) (hg : ∀ i, grp i = 0)
    (x : ι → Letter) : localProfile S grp n x = [wtOn S x] := by
  subst hn
  simp [localProfile, hg]

omit [Fintype ι] in
theorem foldr_bcode_le {V : Submodule Letter (ι → Letter)} :
    ∀ bs : List (Σ t : BlockType, Embed t.size ι), (∀ b ∈ bs, bcode b ≤ V) →
      bs.foldr (fun b V' => bcode b ⊔ V') ⊥ ≤ V
  | [], _ => bot_le
  | b :: bs, h => sup_le (h b List.mem_cons_self)
      (foldr_bcode_le bs fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- The part of a non-root mark: one group, the union of its blocks' sites. -/
theorem exists_markPart1 (hD : SelfDual D) (F : BlockFamily D) (m : Mark) (hm : m.isBlocks = true)
    {p : Part} (hp : m.partOK false p = true) (Bm : List (Σ t : BlockType, Embed t.size ι))
    (hBm : Bm.map (·.1) = m.blocks) (hBF : ∀ b ∈ Bm, b ∈ F.blocks)
    (hpair : Bm.Pairwise fun a b => Disjoint (bsites a) (bsites b)) :
    ∃ P : LocalPart D p, P.sites = blockSites Bm ∧ (∀ b ∈ Bm, bcode b ≤ P.sub) ∧
      p.dims.length = 1 ∧ ∀ i, P.grp i = 0 := by
  cases m with
  | blk t =>
    change Bm.map (·.1) = [t] at hBm
    obtain ⟨b, rfl, hbt⟩ := List.map_eq_singleton_iff.mp hBm
    subst hbt
    have hp' : blockPartOK b.1 false p = true := hp
    have hb := hBF b List.mem_cons_self
    refine ⟨blockLocal hD b.1 (F.valid b hb) b.2 (F.le b hb) false p hp', ?_, ?_, ?_,
      fun i => by simp [blockLocal, blockGrp]⟩
    · show bsites b = bsites b ∪ ∅
      rw [Finset.union_empty]
    · intro b' hb'
      rw [List.mem_singleton] at hb'
      subst hb'
      exact le_rfl
    · rw [(profilesOK_spec (blockPartOK_prof hp')).1]
      rfl
  | merged t k =>
    change (decide (2 ≤ k) && mergedPartOK t k p) = true at hp
    rw [Bool.and_eq_true, decide_eq_true_eq] at hp
    change Bm.map (·.1) = List.replicate k t at hBm
    have ht : ∀ b ∈ Bm, b.1 = t := by
      intro b hb
      have : b.1 ∈ Bm.map (·.1) := List.mem_map_of_mem hb
      rw [hBm] at this
      exact List.eq_of_mem_replicate this
    obtain ⟨es, rfl⟩ := exists_embeds t Bm ht
    have hlen : es.length = k := by
      have := congrArg List.length hBm
      simpa using this
    obtain ⟨e0, he0⟩ : ∃ e, e ∈ es := by
      cases es with
      | nil => simp at hlen; omega
      | cons e _ => exact ⟨e, List.mem_cons_self⟩
    have hvalid : t.Valid := F.valid ⟨t, e0⟩ (hBF _ (List.mem_map_of_mem he0))
    have hle : ∀ e ∈ es, e.image t.code ≤ D := fun e he => F.le _ (hBF _ (List.mem_map_of_mem he))
    have hdisj : es.Pairwise fun e f =>
        Disjoint (Finset.univ.image e.site) (Finset.univ.image f.site) := by
      rw [List.pairwise_map] at hpair
      exact hpair
    have hp2 : mergedPartOK t es.length p = true := by rw [hlen]; exact hp.2
    refine ⟨mergedLocal hD t hvalid es hle hdisj p hp2, ?_, ?_, ?_, fun i => rfl⟩
    · show es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅ =
        (es.map (Sigma.mk t)).foldr (fun b S => bsites b ∪ S) ∅
      rw [List.foldr_map]
      rfl
    · intro b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact le_foldr_sub t.code es e he
    · rw [(mergedOK_spec hp2).1]
      rfl
  | s1 => simp [Mark.isBlocks] at hm
  | w6 => simp [Mark.isBlocks] at hm

/-- The parts of the non-root marks, consecutive blocks of `bs`. -/
theorem exists_markedParts (hD : SelfDual D) (F : BlockFamily D) :
    ∀ (ms : List Mark) (ps : List Part) (bs : List (Σ t : BlockType, Embed t.size ι)),
    List.Forall₂ (fun m p => m.isBlocks = true ∧ m.partOK false p = true) ms ps →
    bs.map (·.1) = ms.flatMap Mark.blocks →
    (∀ b ∈ bs, b ∈ F.blocks) →
    bs.Pairwise (fun a b => Disjoint (bsites a) (bsites b)) →
    ∃ Q : List (Σ p : Part, LocalPart D p),
      Q.map Sigma.fst = ps ∧
      Q.Pairwise (fun a b => Disjoint a.2.sites b.2.sites) ∧
      (∀ x, FilterAux.gwL Q x = (markSites ms bs).map (fun S => wtOn S x)) ∧
      (∀ i, i ∈ sitesU Q ↔ ∃ b ∈ bs, i ∈ bsites b) ∧
      (∀ b ∈ bs, bcode b ≤ DecompAux.subL Q)
  | [], ps, bs, hF2, hmap, _, _ => by
    cases hF2
    have hbs : bs = [] := by simpa using hmap
    subst hbs
    exact ⟨[], rfl, List.Pairwise.nil, fun x => rfl, fun i => by simp [sitesU], by simp⟩
  | m :: ms, ps, bs, hF2, hmap, hbsF, hpair => by
    cases hF2 with
    | @cons _ p _ ps' hmp hF2' =>
    have htd := List.take_append_drop m.blocks.length bs
    have hmap1 : (bs.take m.blocks.length).map (·.1) = m.blocks := by
      rw [List.map_take, hmap, List.flatMap_cons, List.take_left' rfl]
    have hmap2 : (bs.drop m.blocks.length).map (·.1) = ms.flatMap Mark.blocks := by
      rw [List.map_drop, hmap, List.flatMap_cons, List.drop_left' rfl]
    have hpair' := hpair
    rw [← htd, List.pairwise_append] at hpair'
    obtain ⟨hpA, hpB, hcross⟩ := hpair'
    obtain ⟨Q', hQ'fst, hQ'disj, hQ'gw, hQ'sites, hQ'sub⟩ :=
      exists_markedParts hD F ms ps' (bs.drop m.blocks.length) hF2' hmap2
        (fun b hb => hbsF b (List.mem_of_mem_drop hb)) hpB
    obtain ⟨Pm, hPms, hPmsub, hPmdims, hPmgrp⟩ :=
      exists_markPart1 hD F m hmp.1 hmp.2 (bs.take m.blocks.length) hmap1
        (fun b hb => hbsF b (List.mem_of_mem_take hb)) hpA
    refine ⟨⟨p, Pm⟩ :: Q', by simp [hQ'fst], ?_, ?_, ?_, ?_⟩
    · refine List.Pairwise.cons ?_ hQ'disj
      intro q hq
      rw [Finset.disjoint_left]
      intro i hi hi'
      rw [hPms] at hi
      obtain ⟨b, hb, hib⟩ := mem_blockSites.mp hi
      obtain ⟨b', hb', hib'⟩ := (hQ'sites i).mp (mem_sitesU.mpr ⟨q, hq, hi'⟩)
      exact Finset.disjoint_left.mp (hcross b hb b' hb') hib hib'
    · intro x
      rw [FilterAux.gwL_cons, hQ'gw x]
      show localProfile Pm.sites Pm.grp p.dims.length x ++ _ = _
      rw [localProfile_one _ _ hPmdims hPmgrp, hPms]
      rfl
    · intro i
      show i ∈ Pm.sites ∪ sitesU Q' ↔ _
      rw [Finset.mem_union, hQ'sites, hPms, mem_blockSites]
      conv_rhs => rw [← htd]
      simp only [List.mem_append]
      constructor
      · rintro (⟨b, hb, hib⟩ | ⟨b, hb, hib⟩)
        · exact ⟨b, Or.inl hb, hib⟩
        · exact ⟨b, Or.inr hb, hib⟩
      · rintro ⟨b, hb | hb, hib⟩
        · exact Or.inl ⟨b, hb, hib⟩
        · exact Or.inr ⟨b, hb, hib⟩
    · intro b hb
      rw [← htd] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hPmsub b hb).trans (le_subL (a := ⟨p, Pm⟩) List.mem_cons_self)
      · refine (hQ'sub b hb).trans ?_
        rw [DecompAux.subL_cons]
        exact le_sup_right

/-- **A design-rooted system bounds every code it marks.** -/
theorem marked_sound [Fintype D] (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D)
    (root : ι) {it : ITab} (e : DEntry) (hit : itabOK e.sys.N it = true)
    (hchk : checkSys it e.sys e.certs = true) (hN : e.sys.N = Fintype.card ι)
    (hok : e.ok = true) (hmin : e.info.minimum = 6)
    (dd : Design.Data) (p₀ : Part) (hp₀ : e.sys.parts.head? = some p₀)
    (hshape : Design.shapeOK dd p₀ = true)
    (hreps : Design.repsOK dd p₀ 0 (4 ^ dd.reps.length) = true)
    (R : NodeReal F root dd e.info.others)
    (hex : ∀ ex ∈ e.info.excl, ∀ x ∈ D,
      ex.1.test (gwOf R.emb dd.dims e.info.others R.bs x) = true →
        ex.2 = true ∧ x ∈ markedSub R.emb dd.code R.bs) :
    ∀ sg k, k < e.sys.N / 2 → 0 ≤ Lcode D root e.sys.N sg k := by
  classical
  have hs := sysOK_of_checkSys hchk
  unfold DEntry.ok at hok
  rw [hp₀] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hlen, hall⟩, -⟩, hlast⟩, hfilt⟩, hcap⟩, hcerts⟩ := hok
  have hlen' : e.sys.parts.length = e.info.others.length + 2 := by simpa using hlen
  obtain ⟨a, ps, pl, hparts, hps⟩ := split3 e.sys.parts _ hlen'
  have ha : a = p₀ := by
    rw [hparts] at hp₀
    simpa using hp₀
  subst ha
  rw [hparts, List.tail_cons, zip_append_of_length _ ps [pl] hps.symm] at hall
  have hF2 : List.Forall₂ (fun m p => m.isBlocks = true ∧ m.partOK false p = true)
      e.info.others ps := by
    rw [List.forall₂_iff_zip]
    refine ⟨hps.symm, fun {m p} hmp => ?_⟩
    have := List.all_eq_true.mp hall (m, p) hmp
    simpa using this
  rw [hparts, List.getLast?_cons, List.getLast?_concat] at hlast
  have hrest : restPartOK (e.sys.N - (sumN a.dims + (e.info.others.map Mark.size).sum)) pl =
      true := by simpa using hlast
  -- the root's group
  have hdims0 : a.dims = dd.dims := (DesignProof.shapeFacts hshape).dims
  have hhead : a.dims.headD 0 = 1 := by
    have h := hs
    unfold sysOK at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have h' := h.1.1.1.1.1.2
    rw [hparts] at h'
    exact h'
  have hgrp0 : groupOf dd.dims 0 = 0 := by
    rw [← hdims0]
    cases hd : a.dims with
    | nil => rw [hd] at hhead; simp at hhead
    | cons d ds =>
      rw [hd] at hhead
      simp only [List.headD_cons] at hhead
      subst hhead
      exact groupOf_zero (by norm_num)
  -- the parts
  let Dloc := designLocal hD dd R.emb R.hle a hshape hreps
  obtain ⟨Q, hQfst, hQdisj, hQgw, hQsites, hQsub⟩ :=
    exists_markedParts hD F e.info.others ps R.bs hF2 R.htypes R.hbs R.hdisj
  let P : List (Σ p : Part, LocalPart D p) := ⟨a, Dloc⟩ :: Q
  have hDsub : R.emb.image dd.code ≤ DecompAux.subL P := le_subL (a := ⟨a, Dloc⟩) List.mem_cons_self
  have hsubP : ∀ b ∈ R.bs, bcode b ≤ DecompAux.subL P := fun b hb =>
    (hQsub b hb).trans (by rw [DecompAux.subL_cons]; exact le_sup_right)
  have hmarked : markedSub R.emb dd.code R.bs ≤ DecompAux.subL P :=
    sup_le hDsub (foldr_bcode_le R.bs hsubP)
  have hsitesP : ∀ i, i ∈ sitesU P ↔ i ∈ embSites R.emb ∨ ∃ b ∈ R.bs, i ∈ bsites b := by
    intro i
    show i ∈ Finset.univ.image R.emb.site ∪ sitesU Q ↔ _
    rw [Finset.mem_union, hQsites]
    rfl
  have hgw : ∀ x, FilterAux.gwL P x ++ [wtOn (Finset.univ \ sitesU P) x] =
      gwOf R.emb dd.dims e.info.others R.bs x := by
    intro x
    simp only [gwOf]
    rw [FilterAux.gwL_cons, hQgw x]
    congr 2
    · show localProfile (Finset.univ.image R.emb.site) (embGrp R.emb dd.dims) a.dims.length x = _
      unfold localProfile
      rw [hdims0]
      congr 1
      funext g
      congr 1
      ext i
      simp [embSites]
    · congr 1
      ext i
      have h2 : i ∈ R.bs.foldr (fun b S => bsites b ∪ S) ∅ ↔ ∃ b ∈ R.bs, i ∈ bsites b :=
        mem_blockSites
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_union,
        hsitesP, h2]
  rw [hmin] at hfilt
  refine assemble hD hit hchk hN P pl (by rw [hparts]; show _ = (a :: Q.map Sigma.fst) ++ [pl]; rw [hQfst]; rfl)
    ?_ ?_ hrest 6 e.info.excl hfilt ?_ (fun h => absurd h (by norm_num)) ?_
    (Or.inl (List.isEmpty_iff.mp hcap)) ?_
  · refine List.Pairwise.cons ?_ hQdisj
    intro q hq
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨b, hb, hib⟩ := (hQsites i).mp (mem_sitesU.mpr ⟨q, hq, hi'⟩)
    exact Finset.disjoint_left.mp (R.hdisj' b hb) hi hib
  · refine ⟨by simp [P], ?_, ?_⟩
    · show root ∈ Finset.univ.image R.emb.site
      exact Finset.mem_image.mpr ⟨⟨0, R.h0⟩, Finset.mem_univ _, R.hroot⟩
    · show embGrp R.emb dd.dims root = 0
      have h := embGrp_site R.emb dd.dims ⟨0, R.h0⟩
      rw [R.hroot] at h
      rw [h]
      exact hgrp0
  · intro x hx h0 hw
    obtain ⟨b, hb, hxb⟩ := F.complete x hx (weight_eq_four hred hx h0 hw)
    rcases R.hcover b hb with hb' | hle
    · exact hsubP b hb' hxb
    · exact hDsub (hle hxb)
  · intro ex hexm x hx ht _
    rw [hgw x] at ht
    obtain ⟨h1, h2⟩ := hex ex hexm x hx ht
    exact ⟨h1, hmarked h2⟩
  · intro k hk sg
    have h1 := List.all_eq_true.mp hcerts k (List.mem_range.mpr hk)
    have h2 := List.all_eq_true.mp h1 sg (by cases sg <;> simp)
    obtain ⟨c, hc, hc'⟩ := List.any_eq_true.mp h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc'
    exact ⟨c, hc, hc'⟩

end Bound27
