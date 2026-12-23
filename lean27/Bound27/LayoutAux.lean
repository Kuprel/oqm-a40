import Bound27.Blocks
import Bound27.Filter
import Bound27.Parts
import Bound27.SysBound

/-!
# Helpers for `Layout.lean`

* list lemmas: picking blocks of given types out of a pool (`exists_pick`);
* the parts built from blocks, a root, a weight-six word (`exists_…Part`);
* `assemble`: marked parts that are pairwise disjoint, followed by the unmarked
  sites, give a `Marking`; with the filter and cap hypotheses stated on the marked
  parts this yields `L_{s,k} ≥ 0` for every target with a certificate.
-/

namespace Bound27
open Theory.HermitianCode Check Finset

namespace LayoutAux

/-! ## Lists -/

/-- Elements of a pool with prescribed images, the rest of the pool beside them. -/
theorem exists_pick {α β : Type*} (f : α → β) :
    ∀ (l : List β) (pool : List α), l.Subperm (pool.map f) →
      ∃ B C : List α, B.map f = l ∧ (B ++ C).Perm pool
  | [], pool, _ => ⟨[], pool, rfl, List.Perm.refl _⟩
  | a :: l, pool, h => by
    have ha : a ∈ pool.map f := h.subset List.mem_cons_self
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
    have hp : (s ++ b :: t).Perm (b :: (s ++ t)) := List.perm_middle
    have h' : l.Subperm ((s ++ t).map f) := by
      have := (hp.map f).subperm_left.mp h
      rw [List.map_cons] at this
      exact (List.subperm_cons _).mp this
    obtain ⟨B, C, hB, hBC⟩ := exists_pick f l (s ++ t) h'
    exact ⟨b :: B, C, by rw [List.map_cons, hB], (List.Perm.cons b hBC).trans hp.symm⟩

theorem append_diff_perm {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    ((l₁ ++ l₂).diff l₁).Perm l₂ := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_sub, ← Multiset.coe_add, add_tsub_cancel_left]

theorem zip_append_of_length {α β : Type*} :
    ∀ (l : List α) (r r' : List β), l.length = r.length → l.zip (r ++ r') = l.zip r
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: r, r', h => by
    simp only [List.cons_append, List.zip_cons_cons]
    rw [zip_append_of_length l r r' (by simpa using h)]

theorem split3 {α : Type*} (l : List α) (n : ℕ) (h : l.length = n + 2) :
    ∃ a mid z, l = a :: (mid ++ [z]) ∧ mid.length = n := by
  match l, h with
  | a :: rest, h =>
    rcases List.eq_nil_or_concat rest with h' | ⟨mid, z, h'⟩
    · subst h'; simp at h
    · subst h'
      refine ⟨a, mid, z, by rw [List.concat_eq_append], ?_⟩
      simp at h
      omega

theorem sum_range_getD : ∀ l : List ℕ, ∑ k ∈ range l.length, l.getD k 0 = l.sum
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_range_getD l]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}
set_option linter.unusedSectionVars false

theorem pairwise_ne_blocks {l : List (Σ t : BlockType, Embed t.size ι)}
    (h : l.Pairwise fun a b => Disjoint (bsites a) (bsites b)) {a b : Σ t : BlockType, Embed t.size ι}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : Disjoint (bsites a) (bsites b) :=
  @List.Pairwise.forall _ _ _ ⟨fun _ _ h => h.symm⟩ h a ha b hb hab

/-- Two blocks of a family sharing a site are equal. -/
theorem BlockFamily.eq_of_mem {F : BlockFamily D} {a b : Σ t : BlockType, Embed t.size ι}
    (ha : a ∈ F.blocks) (hb : b ∈ F.blocks) {i : ι} (hia : i ∈ bsites a) (hib : i ∈ bsites b) :
    a = b := by
  by_contra hab
  exact Finset.disjoint_left.mp (pairwise_ne_blocks F.disjoint ha hb hab) hia hib

theorem card_bsites (b : Σ t : BlockType, Embed t.size ι) : (bsites b).card = b.1.size :=
  b.2.card_image

/-- The union of the sites of a list of blocks. -/
def blockSites (L : List (Σ t : BlockType, Embed t.size ι)) : Finset ι :=
  L.foldr (fun b S => bsites b ∪ S) ∅

theorem mem_blockSites {L : List (Σ t : BlockType, Embed t.size ι)} {i : ι} :
    i ∈ blockSites L ↔ ∃ b ∈ L, i ∈ bsites b := by
  induction L with
  | nil => simp [blockSites]
  | cons a L ih =>
    show i ∈ bsites a ∪ blockSites L ↔ _
    rw [Finset.mem_union, ih]
    simp

theorem card_blockSites (L : List (Σ t : BlockType, Embed t.size ι))
    (h : L.Pairwise fun a b => Disjoint (bsites a) (bsites b)) :
    (blockSites L).card = (L.map fun b => b.1.size).sum := by
  induction L with
  | nil => simp [blockSites]
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    show (bsites a ∪ blockSites L).card = _
    rw [Finset.card_union_of_disjoint, ih h.2, card_bsites, List.map_cons, List.sum_cons]
    rw [Finset.disjoint_right]
    intro i hi hia
    obtain ⟨b, hb, hib⟩ := mem_blockSites.mp hi
    exact Finset.disjoint_left.mp (h.1 b hb) hia hib

/-! ## Parts -/

/-- The union of the sites of a list of parts. -/
def sitesU (P : List (Σ p : Part, LocalPart D p)) : Finset ι := P.foldr (fun a S => a.2.sites ∪ S) ∅

theorem mem_sitesU {P : List (Σ p : Part, LocalPart D p)} {i : ι} :
    i ∈ sitesU P ↔ ∃ a ∈ P, i ∈ a.2.sites := by
  induction P with
  | nil => simp [sitesU]
  | cons a P ih =>
    show i ∈ a.2.sites ∪ sitesU P ↔ _
    rw [Finset.mem_union, ih]
    simp

theorem LocalPart.card_sites {p : Part} (P : LocalPart D p) : P.sites.card = sumN p.dims := by
  have hU : P.sites = (range p.dims.length).biUnion fun k => P.sites.filter (P.grp · = k) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hi
      exact ⟨P.grp i, P.grp_lt i hi, hi, rfl⟩
    · rintro ⟨_, _, hi, _⟩
      exact hi
  rw [hU, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun k hk => P.sizes k (Finset.mem_range.mp hk), sum_range_getD,
      sumN_eq_sum]
  · intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    exact hkk' ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hi').2)

theorem card_sitesU (P : List (Σ p : Part, LocalPart D p))
    (h : P.Pairwise fun a b => Disjoint a.2.sites b.2.sites) :
    (sitesU P).card = (P.map fun a => sumN a.1.dims).sum := by
  induction P with
  | nil => simp [sitesU]
  | cons a P ih =>
    rw [List.pairwise_cons] at h
    show (a.2.sites ∪ sitesU P).card = _
    rw [Finset.card_union_of_disjoint, ih h.2, LocalPart.card_sites, List.map_cons, List.sum_cons]
    rw [Finset.disjoint_right]
    intro i hi hia
    obtain ⟨b, hb, hib⟩ := mem_sitesU.mp hi
    exact Finset.disjoint_left.mp (h.1 b hb) hia hib

theorem sysOK_sum {s : Sys} (hs : sysOK s = true) :
    sumN (s.parts.map fun p => sumN p.dims) = s.N := by
  unfold sysOK at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact hs.1.1.1.1.2

theorem card_compl_sitesU {s : Sys} (hs : sysOK s = true) (hN : s.N = Fintype.card ι)
    (P : List (Σ p : Part, LocalPart D p)) (hP : P.Pairwise fun a b => Disjoint a.2.sites b.2.sites)
    (pl : Part) (hfst : s.parts = P.map Sigma.fst ++ [pl]) :
    (univ \ sitesU P).card = sumN pl.dims := by
  have h1 := sysOK_sum hs
  rw [hfst, List.map_append, List.map_map, sumN_eq_sum, List.sum_append] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  have h2 := card_sitesU P hP
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h2, ← hN, ← h1]
  simp only [Function.comp_def]
  omega

theorem mem_foldr_sites {n : ℕ} (es : List (Embed n ι)) (i : ι) :
    i ∈ es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅ ↔
      ∃ e ∈ es, i ∈ Finset.univ.image e.site := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.foldr_cons, Finset.mem_union, ih]
    simp

theorem le_foldr_sub {n : ℕ} (U : Code (Fin n)) (es : List (Embed n ι)) :
    ∀ e ∈ es, e.image U ≤ es.foldr (fun e U' => e.image U ⊔ U') ⊥ := by
  induction es with
  | nil => simp
  | cons e es ih =>
    intro f hf
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hf with rfl | hf
    · exact le_sup_left
    · exact (ih f hf).trans le_sup_right

theorem exists_embeds (t : BlockType) (bs : List (Σ t : BlockType, Embed t.size ι))
    (h : ∀ b ∈ bs, b.1 = t) : ∃ es : List (Embed t.size ι), bs = es.map (Sigma.mk t) := by
  induction bs with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    obtain ⟨es, hes⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨t', e⟩ := b
    obtain rfl : t' = t := h _ List.mem_cons_self
    exact ⟨e :: es, by rw [hes]; rfl⟩

/-- An unmarked block of the family. -/
theorem exists_blockPart (hD : SelfDual D) (F : BlockFamily D) {b : Σ t : BlockType, Embed t.size ι}
    (hb : b ∈ F.blocks) {p : Part} (hp : blockPartOK b.1 false p = true) :
    ∃ P : LocalPart D p, P.sites = bsites b ∧ P.sub = bcode b :=
  ⟨blockLocal hD b.1 (F.valid b hb) b.2 (F.le b hb) false p hp, rfl, rfl⟩

/-- The root's block, with the root as standard site 0. -/
theorem exists_rootPart (hD : SelfDual D) (F : BlockFamily D) {b : Σ t : BlockType, Embed t.size ι}
    (hb : b ∈ F.blocks) {root : ι} (hr : root ∈ bsites b) {p : Part}
    (hp : blockPartOK b.1 true p = true) :
    ∃ P : LocalPart D p, P.sites = bsites b ∧ P.sub = bcode b ∧ P.grp root = 0 := by
  obtain ⟨t, e⟩ := b
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
  have hv : t.Valid := F.valid _ hb
  have hle : e.image t.code ≤ D := F.le _ hb
  obtain ⟨e', him, hsites, j, hj0, hj⟩ := rootEmbed t hv e i
  refine ⟨blockLocal hD t hv e' (by rw [him]; exact hle) true p hp, hsites, him, ?_⟩
  show blockGrp e' true (e.site i) = 0
  simp only [blockGrp, if_true]
  rw [if_pos ⟨j, hj0, hj⟩]

/-- Several unmarked blocks of one type, merged. -/
theorem exists_mergedPart (hD : SelfDual D) (F : BlockFamily D) (t : BlockType)
    (bs : List (Σ t : BlockType, Embed t.size ι)) (hbs : ∀ b ∈ bs, b ∈ F.blocks)
    (ht : ∀ b ∈ bs, b.1 = t) (hpair : bs.Pairwise fun a b => Disjoint (bsites a) (bsites b))
    (hne : bs ≠ []) {p : Part} (hp : mergedPartOK t bs.length p = true) :
    ∃ P : LocalPart D p, (∀ i, i ∈ P.sites ↔ ∃ b ∈ bs, i ∈ bsites b) ∧ ∀ b ∈ bs, bcode b ≤ P.sub := by
  obtain ⟨es, rfl⟩ := exists_embeds t bs ht
  have hvalid : t.Valid := by
    obtain ⟨e, he⟩ : ∃ e, e ∈ es := by
      cases es with
      | nil => simp at hne
      | cons e _ => exact ⟨e, List.mem_cons_self⟩
    exact F.valid ⟨t, e⟩ (hbs _ (List.mem_map_of_mem he))
  have hle : ∀ e ∈ es, e.image t.code ≤ D := fun e he => F.le _ (hbs _ (List.mem_map_of_mem he))
  have hdisj : es.Pairwise fun e f => Disjoint (Finset.univ.image e.site) (Finset.univ.image f.site) :=
    by rw [List.pairwise_map] at hpair; exact hpair
  rw [List.length_map] at hp
  refine ⟨mergedLocal hD t hvalid es hle hdisj p hp, ?_, ?_⟩
  · intro i
    show i ∈ es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅ ↔ _
    rw [mem_foldr_sites]
    simp only [List.mem_map]
    constructor
    · rintro ⟨e, he, hi⟩
      exact ⟨⟨t, e⟩, ⟨e, he, rfl⟩, hi⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hi⟩
      exact ⟨e, he, hi⟩
  · intro b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact le_foldr_sub t.code es e he

/-- The root alone. -/
theorem exists_singlePart (root : ι) {p : Part} (hp : singlePartOK p = true) :
    ∃ P : LocalPart D p, P.sites = {root} ∧ P.grp root = 0 :=
  ⟨singleLocal root p hp, rfl, rfl⟩

/-- A weight-six word of `D`, scaled to one. -/
theorem exists_linePart (hD : SelfDual D) {x : ι → Letter} (hx : x ∈ D) (wx : weight x = 6)
    {p : Part} (hp : linePartOK false p = true) :
    ∃ P : LocalPart D p, ∀ i, i ∈ P.sites ↔ x i ≠ 0 := by
  have hc : Fintype.card (supp x) = 6 := by rw [Fintype.card_coe, ← weight_eq, wx]
  let eqv : supp x ≃ Fin 6 := Fintype.equivFinOfCardEq hc
  have hmem : ∀ j : Fin 6, x (eqv.symm j).val ≠ 0 := fun j => mem_supp.mp (eqv.symm j).prop
  let e : Embed 6 ι :=
    { site := fun j => (eqv.symm j).val
      inj := Subtype.val_injective.comp eqv.symm.injective
      scale := fun j => x (eqv.symm j).val
      scale_ne := hmem }
  have hsite : ∀ i, (∃ j, e.site j = i) ↔ x i ≠ 0 := by
    intro i
    constructor
    · rintro ⟨j, rfl⟩
      exact hmem j
    · intro hi
      exact ⟨eqv ⟨i, mem_supp.mpr hi⟩, by simp [e]⟩
  have htl : e.toLin (ones 6) = x := by
    refine e.toLin_eq_of _ _ (fun j => by simp [e, ones]) ?_
    intro m hm
    by_contra h
    obtain ⟨j, hj⟩ := (hsite m).mpr h
    exact hm j hj
  have hle : e.image (lineCode 6) ≤ D := by
    rw [Embed.image, lineCode, Submodule.map_span, Set.image_singleton, Submodule.span_le,
      Set.singleton_subset_iff, htl]
    exact hx
  refine ⟨lineLocal hD e hle false p hp, fun i => ?_⟩
  show i ∈ Finset.univ.image e.site ↔ _
  rw [← hsite i]
  simp

/-! ## Assembling a marking -/

theorem get_zero_append {α : Type*} (P : List α) (r : α) (h : 0 < P.length) (h' : 0 < (P ++ [r]).length) :
    (P ++ [r]).get ⟨0, h'⟩ = P.get ⟨0, h⟩ := by
  simp only [List.get_eq_getElem]
  exact List.getElem_append_left h

/-- Marked parts followed by the unmarked sites. -/
noncomputable def mkMarking (s : Sys) (root : ι) (P : List (Σ p : Part, LocalPart D p)) (pl : Part)
    (hfst : s.parts = P.map Sigma.fst ++ [pl])
    (hdisj : P.Pairwise fun a b => Disjoint a.2.sites b.2.sites)
    (hroot : ∃ h : 0 < P.length, root ∈ (P.get ⟨0, h⟩).2.sites ∧ (P.get ⟨0, h⟩).2.grp root = 0)
    (hrest : restPartOK (univ \ sitesU P).card pl = true) : Marking D s root where
  parts := P ++ [⟨pl, restLocal (univ \ sitesU P) pl hrest⟩]
  fst := by simp [hfst]
  disjoint := by
    rw [List.pairwise_append]
    refine ⟨hdisj, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    show Disjoint a.2.sites (univ \ sitesU P)
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.mp hi').2 (mem_sitesU.mpr ⟨a, ha, hi⟩)
  cover := by
    intro i
    by_cases h : i ∈ sitesU P
    · obtain ⟨a, ha, hi⟩ := mem_sitesU.mp h
      exact ⟨a, List.mem_append_left _ ha, hi⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
  root_mem := by
    obtain ⟨h0, hr, hg⟩ := hroot
    have h0' : 0 < (P ++ [(⟨pl, restLocal (univ \ sitesU P) pl hrest⟩ : Σ p : Part, LocalPart D p)]).length := by
      simp
    refine ⟨h0', ?_⟩
    rw [get_zero_append P _ h0 h0']
    exact ⟨hr, hg⟩

theorem le_subL {P : List (Σ p : Part, LocalPart D p)} {a : Σ p : Part, LocalPart D p} (ha : a ∈ P) :
    a.2.sub ≤ DecompAux.subL P := by
  induction P with
  | nil => simp at ha
  | cons b P ih =>
    rw [DecompAux.subL_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_sup_left
    · exact (ih ha).trans le_sup_right

/-- Weight-four words meeting the part lie in its subcode. -/
def Closed (D : Code ι) (sites : Finset ι) (sub : Submodule Letter (ι → Letter)) : Prop :=
  ∀ y ∈ D, weight y = 4 → (∃ i ∈ sites, y i ≠ 0) → y ∈ sub

theorem four_le_weight (hred : Reduced D) {x : ι → Letter} (hx : x ∈ D) (h0 : x ≠ 0) :
    4 ≤ weight x := by
  have he := even_weight hred.iso ⟨x, hx⟩
  have h2 := hred.no2 x hx
  have hz : weight x ≠ 0 := fun h => h0 (weight_zero_iff.mp h)
  simp only at he
  omega

theorem weight_eq_four (hred : Reduced D) {x : ι → Letter} (hx : x ∈ D) (h0 : x ≠ 0)
    (h6 : weight x < 6) : weight x = 4 := by
  have he := even_weight hred.iso ⟨x, hx⟩
  have h4 := four_le_weight hred hx h0
  simp only at he
  omega

theorem eq_zero_of_wtOn {S : Finset ι} {x : ι → Letter} (h : wtOn S x = weight x) :
    ∀ i ∉ S, x i = 0 := by
  intro i hi
  by_contra hx
  have hlt : wtOn S x < weight x := by
    rw [weight_eq]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, mem_supp.mpr hx, fun h' => hi (Finset.mem_filter.mp h').1⟩
    · intro j hj
      exact mem_supp.mpr (Finset.mem_filter.mp hj).2
  omega

/-- **Assembly.** Pairwise disjoint marked parts, the root in group 0 of the first,
and the unmarked sites last: the filter and cap hypotheses on the marked parts give
`L_{s,k} ≥ 0` for every target with a certificate. -/
theorem assemble [Fintype D] (hD : SelfDual D) {root : ι} {it : ITab} {s : Sys}
    {certs : List Cert} (hit : itabOK s.N it = true) (hchk : checkSys it s certs = true)
    (hN : s.N = Fintype.card ι)
    (P : List (Σ p : Part, LocalPart D p)) (pl : Part) (hfst : s.parts = P.map Sigma.fst ++ [pl])
    (hdisj : P.Pairwise fun a b => Disjoint a.2.sites b.2.sites)
    (hroot : ∃ h : 0 < P.length, root ∈ (P.get ⟨0, h⟩).2.sites ∧ (P.get ⟨0, h⟩).2.grp root = 0)
    {n : ℕ} (hrest : restPartOK n pl = true)
    (m : ℕ) (ex : List (Excl × Bool)) (hf : filterOK m ex s = true)
    (hmin : ∀ x ∈ D, x ≠ 0 → weight x < m → x ∈ DecompAux.subL P)
    (h4 : m = 4 → ∀ x ∈ D, weight x = 4 → (∃ a ∈ P, ∃ i ∈ a.2.sites, x i ≠ 0) →
      x ∈ DecompAux.subL P)
    (hex : ∀ e ∈ ex, ∀ x ∈ D,
      e.1.test (FilterAux.gwL P x ++ [wtOn (univ \ sitesU P) x]) = true →
      weight x = sumN (FilterAux.gwL P x) + wtOn (univ \ sitesU P) x →
      e.2 = true ∧ x ∈ DecompAux.subL P)
    (hcap : s.capTerms = [] ∨ ∃ c, capOK c s = true ∧
      (by classical exact (Finset.univ.filter fun x : ι → Letter =>
        x ∈ D ∧ weight x = 4 ∧ ∀ a ∈ P, ∀ i ∈ a.2.sites, x i = 0).card) ≤ 3 * c)
    (hcerts : ∀ k < s.N / 2, ∀ sg, ∃ c ∈ certs, c.sign = sg ∧ c.k = k) :
    ∀ sg k, k < s.N / 2 → 0 ≤ Lcode D root s.N sg k := by
  classical
  have hs := sysOK_of_checkSys hchk
  have hdims : pl.dims = [n] := (restPartOK_spec hrest).1
  have hcard : (univ \ sitesU P).card = n := by
    rw [card_compl_sitesU hs hN P hdisj pl hfst, hdims]
    simp [sumN]
  have hrest' : restPartOK (univ \ sitesU P).card pl = true := by rw [hcard]; exact hrest
  let M := mkMarking s root P pl hfst hdisj hroot hrest'
  have hsub : DecompAux.subL P ≤ M.sub := FilterAux.subL_append_le P _
  have hmarked : M.marked = P := List.dropLast_concat
  have hgw : ∀ x, M.gw x = FilterAux.gwL P x ++ [wtOn (univ \ sitesU P) x] := by
    intro x
    show FilterAux.gwL (P ++ [_]) x = _
    rw [FilterAux.gwL_append]
    congr 1
    simp only [FilterAux.gwL, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, localProfile]
    show List.map _ (List.range pl.dims.length) = _
    rw [hdims]
    simp [restLocal, wtOn]
  have hcol : ∀ v ∈ D, M.colOf v ∈ s.cols := by
    refine M.hcol hD hs m ex hf (fun x hx h0 hw => hsub (hmin x hx h0 hw))
      (fun hm x hx wx hmeet => hsub (h4 hm x hx wx (hmarked ▸ hmeet))) ?_
    intro e he x hx ht
    rw [hgw] at ht
    have hw : weight x = sumN (FilterAux.gwL P x) + wtOn (univ \ sitesU P) x := by
      rw [FilterAux.weight_eq_sumN M.parts M.disjoint M.cover x]
      show sumN (M.gw x) = _
      rw [hgw, FilterAux.sumN_append]
      simp [sumN]
    obtain ⟨h1, h2⟩ := hex e he x hx ht hw
    exact ⟨h1, hsub h2⟩
  have hC : 0 ≤ (s.cols.map fun c => M.weight c * caprow s c).sum := by
    rcases hcap with h | ⟨c, hc, hcount⟩
    · have : ∀ c, caprow s c = 0 := fun c => by simp [caprow, h]
      simp [this]
    · refine M.cap_nonneg hD hs c hc hcol ⟨⟨pl, restLocal (univ \ sitesU P) pl hrest'⟩, ?_, rfl⟩ ?_
      · show (P ++ [_]).getLast? = _
        simp
      · rw [hmarked]
        convert hcount
  intro sg k hk
  obtain ⟨c, hc, rfl, rfl⟩ := hcerts k hk sg
  exact lcode_nonneg hchk hit M hD hN hcol hC c hc

end LayoutAux

end Bound27
