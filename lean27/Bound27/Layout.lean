import Bound27.Blocks
import Bound27.Filter
import Bound27.Parts
import Bound27.SysBound
import Bound27.LayoutAux

/-!
# Layouts and the systems that cover them

The *layout* of a reduced code with a root is the type of the root's block
(`none` for a root in no tetrad) and the list of types of the other blocks.
A system is described by its marks, minimum, cap and exclusions (`Meta`);
`Entry.ok` checks that the system's parts and filters are the ones its
marks describe. Three kinds of system need no designs:

* *direct*: minimum four, the root's mark and some other blocks marked,
  optionally a cap on the unmarked tetrads (`Meta.applies`);
* *all marked*: a root in no tetrad, every block marked, minimum six;
* the two systems for a root in a lone `D₄` (`lone_sound`).
-/

namespace Bound27
open Theory.HermitianCode Check

/-- The marks that need no designs. -/
inductive Mark
  | s1
  | blk (t : BlockType)
  | merged (t : BlockType) (m : ℕ)
  | w6
  deriving DecidableEq, Repr

def Mark.size : Mark → ℕ
  | .s1 => 1
  | .blk t => t.size
  | .merged t m => m * t.size
  | .w6 => 6

/-- The blocks a non-root mark stands for. -/
def Mark.blocks : Mark → List BlockType
  | .blk t => [t]
  | .merged t m => List.replicate m t
  | _ => []

/-- A mark of blocks only. -/
def Mark.isBlocks : Mark → Bool
  | .blk _ => true
  | .merged _ _ => true
  | _ => false

/-- The check of a system part against its mark; `first` is the root's mark. -/
def Mark.partOK : Mark → Bool → Part → Bool
  | .s1, true, p => singlePartOK p
  | .blk t, first, p => blockPartOK t first p
  | .merged t m, false, p => decide (2 ≤ m) && mergedPartOK t m p
  | .w6, first, p => linePartOK first p
  | _, _, _ => false

/-- What a system assumes. Exclusions: `true` spares the marked subcode's column. -/
structure Meta where
  marks : List Mark
  minimum : ℕ
  cap : Option ℕ
  excl : List (Excl × Bool)
  deriving Repr

/-- A system with its assumptions and certificates. -/
structure Entry where
  info : Meta
  sys : Sys
  certs : List Cert

/-- The parts are the marks' parts and then the unmarked sites, the filter and the
cap are those of the assumptions, and every target `(sign, k)` with `k < N/2` has a
certificate. Must be decidable quickly by the kernel. -/
def Entry.ok (e : Entry) : Bool :=
  let used := (e.info.marks.map Mark.size).sum
  e.sys.parts.length == e.info.marks.length + 1 &&
  ((e.info.marks.zip e.sys.parts).zipIdx.all fun x => x.1.1.partOK (x.2 == 0) x.1.2) &&
  decide (used ≤ e.sys.N) &&
  (e.sys.parts.getLast?.any fun p => restPartOK (e.sys.N - used) p) &&
  filterOK e.info.minimum e.info.excl e.sys &&
  (match e.info.cap with
    | none => e.sys.capTerms.isEmpty
    | some c => capOK c e.sys) &&
  ((List.range (e.sys.N / 2)).all fun k => [true, false].all fun sg =>
    e.certs.any fun c => c.sign == sg && c.k == k)

/-- The root's block type (`none`: a root in no tetrad) and the other blocks' types. -/
structure Layout where
  root : Option BlockType
  others : List BlockType
  deriving DecidableEq, Repr

def Mark.rootIs : Mark → Option BlockType → Bool
  | .s1, none => true
  | .blk t, some t' => t == t'
  | _, _ => false

/-- Multiset inclusion by counts. -/
def subBag (a b : List BlockType) : Bool := a.all fun t => decide (a.count t ≤ b.count t)

/-- A direct system covers the layout: minimum four, no exclusions, the root's
mark matches, the other marks are blocks of the layout, and the unmarked blocks
have at most `cap` lines. -/
def Meta.applies (μ : Meta) (ℓ : Layout) : Bool :=
  match μ.marks with
  | [] => false
  | m0 :: ms =>
    μ.minimum == 4 && μ.excl.isEmpty && m0.rootIs ℓ.root && ms.all Mark.isBlocks &&
    subBag (ms.flatMap Mark.blocks) ℓ.others &&
    match μ.cap with
    | none => true
    | some c => decide (((ℓ.others.diff (ms.flatMap Mark.blocks)).map BlockType.lines).sum ≤ c)

/-- An all-marked system for a root in no tetrad: every block marked, minimum six. -/
def Meta.allMarked (μ : Meta) (ℓ : Layout) : Bool :=
  match μ.marks with
  | [] => false
  | m0 :: ms =>
    μ.minimum == 6 && μ.excl.isEmpty && μ.cap.isNone && m0.rootIs ℓ.root &&
    ms.all Mark.isBlocks &&
    subBag (ms.flatMap Mark.blocks) ℓ.others && subBag ℓ.others (ms.flatMap Mark.blocks)

/-- The two systems for a root in a lone `D₄`. -/
def loneW6 : Meta := ⟨[.blk (.d 2), .w6], 6, none, []⟩
def loneFree : Meta := ⟨[.blk (.d 2)], 6, none, [(.free6, false)]⟩
def lone : Layout := ⟨some (.d 2), []⟩

/-! ## All layouts on `N` sites -/

/-- The block types that fit in `N` sites. -/
def allTypes (N : ℕ) : List BlockType :=
  ([BlockType.e5, .e7] ++ (List.range (N / 2 + 1)).filterMap fun k =>
    if 2 ≤ k then some (BlockType.d k) else none).filter fun t => decide (t.size ≤ N)

/-- The lists of types in the order of `ts`, with repetition, of total size at most `room`. -/
def fits (room : ℕ) : List BlockType → List (List BlockType)
  | [] => [[]]
  | t :: ts => (List.range (room / t.size + 1)).flatMap fun j =>
      (fits (room - j * t.size) ts).map (List.replicate j t ++ ·)

/-- Every layout on `N` sites. -/
def cases (N : ℕ) : List Layout :=
  (none :: (allTypes N).map some).flatMap fun r =>
    (fits (N - (r.map BlockType.size).getD 1) (allTypes N)).map fun os => ⟨r, os⟩

/-- Every layout on `N` sites has a direct system or is skipped. -/
def coverExcept (N : ℕ) (direct : List Meta) (skip : Layout → Bool) : Bool :=
  (cases N).all fun ℓ => direct.any (·.applies ℓ) || skip ℓ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-- The layout of a block family seen from the root. -/
def layoutOf (F : BlockFamily D) (root : ι) : Layout where
  root := (F.blocks.find? fun b => decide (root ∈ bsites b)).map (·.1)
  others := (F.blocks.filter fun b => decide (root ∉ bsites b)).map (·.1)

open LayoutAux

/-! ## Helpers -/

theorem subBag_iff {a b : List BlockType} : subBag a b = true ↔ a.Subperm b := by
  unfold subBag
  rw [List.all_eq_true, List.subperm_ext_iff]
  simp only [decide_eq_true_eq]

theorem mem_allTypes {N : ℕ} {t : BlockType} (ht : t.Valid) (hs : t.size ≤ N) : t ∈ allTypes N := by
  unfold allTypes
  rw [List.mem_filter, decide_eq_true_eq]
  refine ⟨?_, hs⟩
  cases t with
  | d k =>
    have hk : 2 ≤ k := ht
    have h2 : 2 * k ≤ N := hs
    apply List.mem_append_right
    rw [List.mem_filterMap]
    exact ⟨k, List.mem_range.mpr (by omega), by simp [hk]⟩
  | e5 => simp
  | e7 => simp

theorem size_pos_of_mem_allTypes {N : ℕ} {t : BlockType} (h : t ∈ allTypes N) : 0 < t.size := by
  unfold allTypes at h
  obtain ⟨h1, -⟩ := List.mem_filter.mp h
  rcases List.mem_append.mp h1 with h1 | h1
  · rcases List.mem_cons.mp h1 with rfl | h1
    · show 0 < 5; omega
    · rcases List.mem_cons.mp h1 with rfl | h1
      · show 0 < 7; omega
      · simp at h1
  · obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp h1
    by_cases h2 : 2 ≤ k
    · rw [if_pos h2] at hk
      cases hk
      show 0 < 2 * k
      omega
    · rw [if_neg h2] at hk
      cases hk

/-- `fits` lists every multiset over `ts` of total size at most `room`. -/
theorem fits_complete : ∀ (ts : List BlockType) (room : ℕ) (os : List BlockType),
    (∀ t ∈ ts, 0 < t.size) → (∀ t ∈ os, t ∈ ts) → (os.map BlockType.size).sum ≤ room →
    ∃ os' ∈ fits room ts, os'.Perm os
  | [], room, os, _, hos, _ => by
    refine ⟨[], by simp [fits], ?_⟩
    cases os with
    | nil => exact List.Perm.refl _
    | cons a _ => exact absurd (hos a List.mem_cons_self) (by simp)
  | t :: ts, room, os, hpos, hos, hsum => by
    have ht := hpos t List.mem_cons_self
    have hperm : (List.replicate (os.count t) t ++ os.filter fun x => !(x == t)).Perm os := by
      have := List.filter_append_perm (fun x => x == t) os
      rwa [List.filter_beq] at this
    have hsum' : (os.map BlockType.size).sum =
        os.count t * t.size + ((os.filter fun x => !(x == t)).map BlockType.size).sum := by
      rw [← (hperm.map _).sum_eq, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, smul_eq_mul]
    have hj : os.count t ≤ room / t.size := (Nat.le_div_iff_mul_le ht).mpr (by omega)
    obtain ⟨os'', hmem, hp⟩ := fits_complete ts (room - os.count t * t.size)
      (os.filter fun x => !(x == t))
      (fun u hu => hpos u (List.mem_cons_of_mem _ hu))
      (fun u hu => by
        obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
        rcases List.mem_cons.mp (hos u hu1) with rfl | h
        · simp at hu2
        · exact h)
      (by omega)
    refine ⟨List.replicate (os.count t) t ++ os'', ?_, (hp.append_left _).trans hperm⟩
    simp only [fits, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨os.count t, by omega, os'', hmem, rfl⟩

/-- **Every layout is listed.** -/
theorem layout_mem_cases (F : BlockFamily D) (root : ι) :
    ∃ ℓ ∈ cases (Fintype.card ι), ℓ.root = (layoutOf F root).root ∧
      ℓ.others.Perm (layoutOf F root).others := by
  set N := Fintype.card ι with hN
  let pool := F.blocks.filter fun b => decide (root ∉ bsites b)
  have hpoolF : ∀ b ∈ pool, b ∈ F.blocks ∧ root ∉ bsites b := fun b hb => by
    simpa [pool] using hb
  have hpool : pool.Pairwise fun a b => Disjoint (bsites a) (bsites b) :=
    F.disjoint.sublist List.filter_sublist
  have hsizeN : ∀ b ∈ F.blocks, b.1.size ≤ N := fun b _ => by
    rw [← card_bsites]
    exact Finset.card_le_univ _
  have hothers : (layoutOf F root).others = pool.map (·.1) := rfl
  have hall : ∀ t ∈ (layoutOf F root).others, t ∈ allTypes N := by
    intro t ht
    rw [hothers] at ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    exact mem_allTypes (F.valid b (hpoolF b hb).1) (hsizeN b (hpoolF b hb).1)
  have hsumpool : ((layoutOf F root).others.map BlockType.size).sum = (blockSites pool).card := by
    rw [hothers, card_blockSites pool hpool, List.map_map]
    rfl
  have hpos : ∀ t ∈ allTypes N, 0 < t.size := fun t h => size_pos_of_mem_allTypes h
  cases hfind : F.blocks.find? (fun b => decide (root ∈ bsites b)) with
  | none =>
    have hsum : ((layoutOf F root).others.map BlockType.size).sum ≤ N - 1 := by
      rw [hsumpool]
      have hsub : blockSites pool ⊆ Finset.univ.erase root := by
        intro i hi
        obtain ⟨b, hb, hib⟩ := mem_blockSites.mp hi
        exact Finset.mem_erase.mpr ⟨fun h => (hpoolF b hb).2 (h ▸ hib), Finset.mem_univ _⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
      exact this
    obtain ⟨os', hmem, hp⟩ := fits_complete (allTypes N) (N - 1) _ hpos hall hsum
    refine ⟨⟨none, os'⟩, ?_, by simp [layoutOf, hfind], hp⟩
    unfold cases
    rw [List.mem_flatMap]
    exact ⟨none, List.mem_cons_self, List.mem_map.mpr ⟨os', hmem, rfl⟩⟩
  | some rb =>
    have hrb : rb ∈ F.blocks := List.mem_of_find?_eq_some hfind
    have hroot : root ∈ bsites rb := by simpa using List.find?_some hfind
    have hsum : ((layoutOf F root).others.map BlockType.size).sum ≤ N - rb.1.size := by
      rw [hsumpool]
      have hd : Disjoint (blockSites pool) (bsites rb) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        obtain ⟨b, hb, hib⟩ := mem_blockSites.mp hi
        have := BlockFamily.eq_of_mem (hpoolF b hb).1 hrb hib hi'
        subst this
        exact (hpoolF b hb).2 hroot
      have := Finset.card_le_univ (blockSites pool ∪ bsites rb)
      rw [Finset.card_union_of_disjoint hd, card_bsites] at this
      omega
    obtain ⟨os', hmem, hp⟩ := fits_complete (allTypes N) (N - rb.1.size) _ hpos hall hsum
    refine ⟨⟨some rb.1, os'⟩, ?_, by simp [layoutOf, hfind], hp⟩
    unfold cases
    rw [List.mem_flatMap]
    exact ⟨some rb.1, List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨rb.1, mem_allTypes (F.valid rb hrb) (hsizeN rb hrb), rfl⟩), List.mem_map.mpr ⟨os', hmem, rfl⟩⟩

/-- The layout's applicability depends only on the multiset of other blocks. -/
theorem Meta.applies_perm (μ : Meta) {ℓ ℓ' : Layout} (hr : ℓ.root = ℓ'.root)
    (hp : ℓ.others.Perm ℓ'.others) : μ.applies ℓ = μ.applies ℓ' := by
  obtain ⟨marks, minimum, cap, excl⟩ := μ
  obtain ⟨r, os⟩ := ℓ
  obtain ⟨r', os'⟩ := ℓ'
  simp only at hr hp
  subst hr
  cases marks with
  | nil => rfl
  | cons m0 ms =>
    have h1 : subBag (ms.flatMap Mark.blocks) os = subBag (ms.flatMap Mark.blocks) os' := by
      rw [Bool.eq_iff_iff, subBag_iff, subBag_iff]
      exact hp.subperm_left
    have h2 : ((os.diff (ms.flatMap Mark.blocks)).map BlockType.lines).sum =
        ((os'.diff (ms.flatMap Mark.blocks)).map BlockType.lines).sum :=
      ((hp.diff_right _).map _).sum_eq
    simp only [Meta.applies, h1, h2]

theorem Meta.allMarked_perm (μ : Meta) {ℓ ℓ' : Layout} (hr : ℓ.root = ℓ'.root)
    (hp : ℓ.others.Perm ℓ'.others) : μ.allMarked ℓ = μ.allMarked ℓ' := by
  obtain ⟨marks, minimum, cap, excl⟩ := μ
  obtain ⟨r, os⟩ := ℓ
  obtain ⟨r', os'⟩ := ℓ'
  simp only at hr hp
  subst hr
  cases marks with
  | nil => rfl
  | cons m0 ms =>
    have h1 : subBag (ms.flatMap Mark.blocks) os = subBag (ms.flatMap Mark.blocks) os' := by
      rw [Bool.eq_iff_iff, subBag_iff, subBag_iff]
      exact hp.subperm_left
    have h2 : subBag os (ms.flatMap Mark.blocks) = subBag os' (ms.flatMap Mark.blocks) := by
      rw [Bool.eq_iff_iff, subBag_iff, subBag_iff]
      exact hp.subperm_right
    simp only [Meta.allMarked, h1, h2]

/-! ## Soundness of the three kinds of system -/

theorem all_zipIdx_marks : ∀ (l : List (Mark × Part)) (n : ℕ),
    ((l.zipIdx (n + 1)).all fun x => x.1.1.partOK (x.2 == 0) x.1.2) =
      l.all fun x => x.1.partOK false x.2
  | [], _ => rfl
  | a :: l, n => by
    rw [List.zipIdx_cons, List.all_cons, List.all_cons, all_zipIdx_marks l (n + 1)]
    simp

theorem Entry.ok_spec {e : Entry} (h : e.ok = true) {m0 : Mark} {ms : List Mark}
    (hm : e.info.marks = m0 :: ms) :
    ∃ p0 ps pl, e.sys.parts = p0 :: (ps ++ [pl]) ∧ m0.partOK true p0 = true ∧
      List.Forall₂ (fun m p => m.partOK false p = true) ms ps ∧
      restPartOK (e.sys.N - ((m0 :: ms).map Mark.size).sum) pl = true ∧
      filterOK e.info.minimum e.info.excl e.sys = true ∧
      (e.info.cap = none → e.sys.capTerms = []) ∧
      (∀ c, e.info.cap = some c → capOK c e.sys = true) ∧
      ∀ k < e.sys.N / 2, ∀ sg, ∃ c ∈ e.certs, c.sign = sg ∧ c.k = k := by
  unfold Entry.ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, hall⟩, -⟩, hlast⟩, hfilt⟩, hcap⟩, hcerts⟩ := h
  rw [hm] at hlen hall hlast
  have hlen' : e.sys.parts.length = ms.length + 2 := by simpa using hlen
  obtain ⟨p0, ps, pl, hparts, hps⟩ := split3 e.sys.parts ms.length hlen'
  rw [hparts, List.zip_cons_cons, zip_append_of_length ms ps [pl] hps.symm, List.zipIdx_cons,
    List.all_cons, Bool.and_eq_true, all_zipIdx_marks] at hall
  obtain ⟨h0, hrest⟩ := hall
  refine ⟨p0, ps, pl, hparts, by simpa using h0, ?_, ?_, hfilt, ?_, ?_, ?_⟩
  · rw [List.forall₂_iff_zip]
    refine ⟨hps.symm, fun {a b} hab => ?_⟩
    exact List.all_eq_true.mp hrest (a, b) hab
  · rw [hparts, List.getLast?_cons, List.getLast?_concat] at hlast
    simpa using hlast
  · intro hc
    rw [hc] at hcap
    simpa using hcap
  · intro c hc
    rw [hc] at hcap
    simpa using hcap
  · intro k hk sg
    have h1 := List.all_eq_true.mp hcerts k (List.mem_range.mpr hk)
    have h2 := List.all_eq_true.mp h1 sg (by cases sg <;> simp)
    obtain ⟨c, hc, hc'⟩ := List.any_eq_true.mp h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc'
    exact ⟨c, hc, hc'⟩

theorem exists_root_part (hD : SelfDual D) (F : BlockFamily D) (root : ι) {m0 : Mark} {p0 : Part}
    (hp0 : m0.partOK true p0 = true) (hroot : m0.rootIs (layoutOf F root).root = true) :
    ∃ P0 : LocalPart D p0, root ∈ P0.sites ∧ P0.grp root = 0 ∧ Closed D P0.sites P0.sub ∧
      (∀ b ∈ F.blocks, root ∉ bsites b → Disjoint P0.sites (bsites b)) ∧
      (∀ b ∈ F.blocks, root ∈ bsites b → bcode b ≤ P0.sub ∧ ∀ i ∈ bsites b, i ∈ P0.sites) := by
  cases m0 with
  | s1 =>
    have hno : ∀ b ∈ F.blocks, root ∉ bsites b := by
      intro b hb hr
      cases h : F.blocks.find? (fun b => decide (root ∈ bsites b)) with
      | none =>
        have := List.find?_eq_none.mp h b hb
        simp [hr] at this
      | some rb => simp [layoutOf, h, Mark.rootIs] at hroot
    obtain ⟨P0, hs, hg⟩ := exists_singlePart (D := D) root (show singlePartOK p0 = true from hp0)
    refine ⟨P0, by simp [hs], hg, ?_, ?_, ?_⟩
    · rintro y hy wy ⟨i, hi, hyi⟩
      rw [hs, Finset.mem_singleton] at hi
      subst hi
      obtain ⟨b, hb, hyb⟩ := F.complete y hy wy
      exact absurd (mem_bsites_of_mem hyb hyi) (hno b hb)
    · intro b _ hr
      rw [hs, Finset.disjoint_singleton_left]
      exact hr
    · intro b hb hr
      exact absurd hr (hno b hb)
  | blk t =>
    obtain ⟨rb, hfind, rfl⟩ : ∃ rb, F.blocks.find? (fun b => decide (root ∈ bsites b)) = some rb ∧
        rb.1 = t := by
      cases h : F.blocks.find? (fun b => decide (root ∈ bsites b)) with
      | none => simp [layoutOf, h, Mark.rootIs] at hroot
      | some rb =>
        simp [layoutOf, h, Mark.rootIs] at hroot
        exact ⟨rb, rfl, hroot.symm⟩
    have hrb : rb ∈ F.blocks := List.mem_of_find?_eq_some hfind
    have hr : root ∈ bsites rb := by simpa using List.find?_some hfind
    obtain ⟨P0, hs, hsub, hg⟩ :=
      exists_rootPart hD F hrb hr (show blockPartOK rb.1 true p0 = true from hp0)
    refine ⟨P0, hs ▸ hr, hg, ?_, ?_, ?_⟩
    · rintro y hy wy ⟨i, hi, hyi⟩
      rw [hsub]
      rw [hs] at hi
      exact F.closed rb hrb y hy wy ⟨i, hi, hyi⟩
    · intro b hb hbr
      rw [hs]
      exact pairwise_ne_blocks F.disjoint hrb hb (fun h => hbr (h ▸ hr))
    · intro b hb hbr
      obtain rfl := BlockFamily.eq_of_mem hb hrb hbr hr
      exact ⟨hsub ▸ le_rfl, fun i hi => hs ▸ hi⟩
  | merged t k => simp [Mark.rootIs] at hroot
  | w6 => simp [Mark.rootIs] at hroot

theorem exists_markPart (hD : SelfDual D) (F : BlockFamily D) (m : Mark) (hm : m.isBlocks = true)
    {p : Part} (hp : m.partOK false p = true) (Bm : List (Σ t : BlockType, Embed t.size ι))
    (hBm : Bm.map Sigma.fst = m.blocks) (hBF : ∀ b ∈ Bm, b ∈ F.blocks)
    (hpair : Bm.Pairwise fun a b => Disjoint (bsites a) (bsites b)) :
    ∃ P : LocalPart D p, (∀ i, i ∈ P.sites ↔ ∃ b ∈ Bm, i ∈ bsites b) ∧
      ∀ b ∈ Bm, bcode b ≤ P.sub := by
  cases m with
  | blk t =>
    change Bm.map Sigma.fst = [t] at hBm
    obtain ⟨b, rfl, hbt⟩ := List.map_eq_singleton_iff.mp hBm
    subst hbt
    obtain ⟨P, hs, hsub⟩ :=
      exists_blockPart hD F (hBF b List.mem_cons_self) (show blockPartOK b.1 false p = true from hp)
    refine ⟨P, fun i => by simp [hs], fun b' hb' => ?_⟩
    rw [List.mem_singleton] at hb'
    subst hb'
    rw [hsub]
  | merged t k =>
    change (decide (2 ≤ k) && mergedPartOK t k p) = true at hp
    rw [Bool.and_eq_true, decide_eq_true_eq] at hp
    change Bm.map Sigma.fst = List.replicate k t at hBm
    have hlen : Bm.length = k := by
      have := congrArg List.length hBm
      simpa using this
    have ht : ∀ b ∈ Bm, b.1 = t := by
      intro b hb
      have : b.1 ∈ Bm.map Sigma.fst := List.mem_map_of_mem hb
      rw [hBm] at this
      exact List.eq_of_mem_replicate this
    have hne : Bm ≠ [] := by
      intro h
      rw [h] at hlen
      simp at hlen
      omega
    exact exists_mergedPart hD F t Bm hBF ht hpair hne (by rw [hlen]; exact hp.2)
  | s1 => simp [Mark.isBlocks] at hm
  | w6 => simp [Mark.isBlocks] at hm

theorem exists_restParts (hD : SelfDual D) (F : BlockFamily D) :
    ∀ (ms : List Mark) (ps : List Part) (pool : List (Σ t : BlockType, Embed t.size ι)),
    List.Forall₂ (fun m p => m.partOK false p = true) ms ps →
    (∀ m ∈ ms, m.isBlocks = true) →
    (ms.flatMap Mark.blocks).Subperm (pool.map Sigma.fst) →
    (∀ b ∈ pool, b ∈ F.blocks) →
    pool.Pairwise (fun a b => Disjoint (bsites a) (bsites b)) →
    ∃ (Q : List (Σ p : Part, LocalPart D p)) (B C : List (Σ t : BlockType, Embed t.size ι)),
      Q.map Sigma.fst = ps ∧ (B ++ C).Perm pool ∧ B.map Sigma.fst = ms.flatMap Mark.blocks ∧
      Q.Pairwise (fun a b => Disjoint a.2.sites b.2.sites) ∧
      (∀ q ∈ Q, ∀ i ∈ q.2.sites, ∃ b ∈ B, i ∈ bsites b) ∧
      (∀ b ∈ B, bcode b ≤ DecompAux.subL Q ∧ ∀ i ∈ bsites b, i ∈ sitesU Q) ∧
      (∀ q ∈ Q, Closed D q.2.sites q.2.sub)
  | [], ps, pool, hF2, _, _, _, _ => by
    cases hF2
    exact ⟨[], [], pool, rfl, List.Perm.refl _, rfl, List.Pairwise.nil, by simp, by simp, by simp⟩
  | m :: ms, ps, pool, hF2, hblk, hsub, hpoolF, hpool => by
    cases hF2 with
    | @cons _ p _ ps' hmp hF2' =>
    rw [List.flatMap_cons] at hsub
    obtain ⟨B0, C0, hB0, hB0C0⟩ := exists_pick Sigma.fst _ pool hsub
    obtain ⟨Bm, Bs, rfl, hBm, hBs⟩ := List.map_eq_append_iff.mp hB0
    have hperm1 : (Bm ++ (Bs ++ C0)).Perm pool := by
      rw [← List.append_assoc]
      exact hB0C0
    have hpair1 : (Bm ++ (Bs ++ C0)).Pairwise (fun a b => Disjoint (bsites a) (bsites b)) :=
      (hperm1.pairwise_iff (fun h => h.symm)).mpr hpool
    rw [List.pairwise_append] at hpair1
    obtain ⟨hpBm, hpPool', hcross⟩ := hpair1
    have hmemPool : ∀ b, b ∈ Bm ++ (Bs ++ C0) → b ∈ F.blocks :=
      fun b hb => hpoolF b (hperm1.mem_iff.mp hb)
    obtain ⟨Q', B', C', hQ'fst, hB'C', hB'map, hQ'disj, hQ'sites, hB'marked, hQ'closed⟩ :=
      exists_restParts hD F ms ps' (Bs ++ C0) hF2'
        (fun m' hm' => hblk m' (List.mem_cons_of_mem _ hm'))
        (by rw [← hBs, List.map_append]; exact (List.sublist_append_left _ _).subperm)
        (fun b hb => hmemPool b (List.mem_append_right _ hb)) hpPool'
    obtain ⟨Pm, hPmsites, hPmsub⟩ := exists_markPart hD F m (hblk m List.mem_cons_self) hmp Bm hBm
      (fun b hb => hmemPool b (List.mem_append_left _ hb)) hpBm
    refine ⟨⟨p, Pm⟩ :: Q', Bm ++ B', C', by simp [hQ'fst], ?_,
      by rw [List.map_append, hBm, hB'map, List.flatMap_cons], ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      exact (hB'C'.append_left Bm).trans hperm1
    · refine List.Pairwise.cons ?_ hQ'disj
      intro q hq
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨b, hb, hib⟩ := (hPmsites i).mp hi
      obtain ⟨b', hb', hib'⟩ := hQ'sites q hq i hi'
      have hb'pool : b' ∈ Bs ++ C0 := hB'C'.mem_iff.mp (List.mem_append_left _ hb')
      exact Finset.disjoint_left.mp (hcross b hb b' hb'pool) hib hib'
    · intro q hq i hi
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨b, hb, hib⟩ := (hPmsites i).mp hi
        exact ⟨b, List.mem_append_left _ hb, hib⟩
      · obtain ⟨b, hb, hib⟩ := hQ'sites q hq i hi
        exact ⟨b, List.mem_append_right _ hb, hib⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact ⟨(hPmsub b hb).trans (le_subL (a := ⟨p, Pm⟩) List.mem_cons_self), fun i hi =>
          mem_sitesU.mpr ⟨⟨p, Pm⟩, List.mem_cons_self, (hPmsites i).mpr ⟨b, hb, hi⟩⟩⟩
      · obtain ⟨h1, h2⟩ := hB'marked b hb
        refine ⟨h1.trans ?_, fun i hi => ?_⟩
        · rw [DecompAux.subL_cons]
          exact le_sup_right
        · obtain ⟨q, hq, hiq⟩ := mem_sitesU.mp (h2 i hi)
          exact mem_sitesU.mpr ⟨q, List.mem_cons_of_mem _ hq, hiq⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rintro y hy wy ⟨i, hi, hyi⟩
        obtain ⟨b, hb, hib⟩ := (hPmsites i).mp hi
        exact hPmsub b hb
          (F.closed b (hmemPool b (List.mem_append_left _ hb)) y hy wy ⟨i, hib, hyi⟩)
      · exact hQ'closed q hq

theorem exists_layout_parts (hD : SelfDual D) (F : BlockFamily D) (root : ι)
    {m0 : Mark} {ms : List Mark} {p0 : Part} {ps : List Part}
    (hp0 : m0.partOK true p0 = true)
    (hps : List.Forall₂ (fun m p => m.partOK false p = true) ms ps)
    (hroot : m0.rootIs (layoutOf F root).root = true) (hblk : ∀ m ∈ ms, m.isBlocks = true)
    (hsub : (ms.flatMap Mark.blocks).Subperm (layoutOf F root).others) :
    ∃ (P : List (Σ p : Part, LocalPart D p)) (Mb C : List (Σ t : BlockType, Embed t.size ι)),
      P.map Sigma.fst = p0 :: ps ∧
      P.Pairwise (fun a b => Disjoint a.2.sites b.2.sites) ∧
      (∃ h : 0 < P.length, root ∈ (P.get ⟨0, h⟩).2.sites ∧ (P.get ⟨0, h⟩).2.grp root = 0) ∧
      (∀ a ∈ P, Closed D a.2.sites a.2.sub) ∧
      (Mb ++ C).Perm F.blocks ∧
      (∀ b ∈ Mb, bcode b ≤ DecompAux.subL P ∧ ∀ i ∈ bsites b, i ∈ sitesU P) ∧
      (C.map Sigma.fst).Perm ((layoutOf F root).others.diff (ms.flatMap Mark.blocks)) := by
  obtain ⟨P0, hr0, hg0, hcl0, hdj0, hmk0⟩ := exists_root_part hD F root hp0 hroot
  let pool := F.blocks.filter fun b => decide (root ∉ bsites b)
  have hpoolF : ∀ b ∈ pool, b ∈ F.blocks ∧ root ∉ bsites b := fun b hb => by
    simpa [pool] using hb
  have hpool : pool.Pairwise fun a b => Disjoint (bsites a) (bsites b) :=
    F.disjoint.sublist List.filter_sublist
  obtain ⟨Q, B, C, hQfst, hBC, hBmap, hQdisj, hQsites, hBmarked, hQclosed⟩ :=
    exists_restParts hD F ms ps pool hps hblk hsub (fun b hb => (hpoolF b hb).1) hpool
  refine ⟨⟨p0, P0⟩ :: Q, F.blocks.filter (fun b => decide (root ∈ bsites b)) ++ B, C,
    by simp [hQfst], ?_, ⟨by simp, hr0, hg0⟩, ?_, ?_, ?_, ?_⟩
  · refine List.Pairwise.cons ?_ hQdisj
    intro q hq
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨b, hb, hib⟩ := hQsites q hq i hi'
    have hbp := hpoolF b (hBC.mem_iff.mp (List.mem_append_left _ hb))
    exact Finset.disjoint_left.mp (hdj0 b hbp.1 hbp.2) hi hib
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hcl0
    · exact hQclosed a ha
  · rw [List.append_assoc]
    refine (hBC.append_left _).trans ?_
    have hfe : F.blocks.filter (fun b => !decide (root ∈ bsites b)) = pool := by
      apply List.filter_congr
      intro b _
      simp
    have := List.filter_append_perm (fun b => decide (root ∈ bsites b)) F.blocks
    rw [hfe] at this
    exact this
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hbF, hbr⟩ := List.mem_filter.mp hb
      obtain ⟨h1, h2⟩ := hmk0 b hbF (of_decide_eq_true hbr)
      exact ⟨h1.trans (le_subL (a := ⟨p0, P0⟩) List.mem_cons_self),
        fun i hi => mem_sitesU.mpr ⟨_, List.mem_cons_self, h2 i hi⟩⟩
    · obtain ⟨h1, h2⟩ := hBmarked b hb
      refine ⟨h1.trans (by rw [DecompAux.subL_cons]; exact le_sup_right), fun i hi => ?_⟩
      obtain ⟨q, hq, hiq⟩ := mem_sitesU.mp (h2 i hi)
      exact mem_sitesU.mpr ⟨q, List.mem_cons_of_mem _ hq, hiq⟩
  · have h1 : (layoutOf F root).others.Perm (B.map Sigma.fst ++ C.map Sigma.fst) := by
      rw [← List.map_append]
      exact (hBC.map _).symm
    rw [← hBmap]
    exact ((h1.diff_right _).trans (append_diff_perm _ _)).symm

/-- **A direct system bounds every code whose layout it covers.** -/
theorem direct_sound [Fintype D] (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    {it : ITab} (e : Entry) (hit : itabOK e.sys.N it = true)
    (hchk : checkSys it e.sys e.certs = true) (hN : e.sys.N = Fintype.card ι)
    (hok : e.ok = true) (happ : e.info.applies (layoutOf F root) = true) :
    ∀ sg k, k < e.sys.N / 2 → 0 ≤ Lcode D root e.sys.N sg k := by
  classical
  cases hm : e.info.marks with
  | nil => simp [Meta.applies, hm] at happ
  | cons m0 ms =>
  simp only [Meta.applies, hm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at happ
  obtain ⟨⟨⟨⟨⟨hmin4, hexcl⟩, hroot⟩, hblk⟩, hsub⟩, hcapA⟩ := happ
  obtain ⟨p0, ps, pl, hparts, hp0, hps, hrest, hfilt, hcapN, hcapS, hcerts⟩ := Entry.ok_spec hok hm
  obtain ⟨P, Mb, C, hPfst, hPdisj, hProot, hPclosed, hMbC, hMb, hCmap⟩ :=
    exists_layout_parts hD F root hp0 hps hroot hblk (subBag_iff.mp hsub)
  have hex : e.info.excl = [] := List.isEmpty_iff.mp hexcl
  rw [hmin4, hex] at hfilt
  refine assemble hD hit hchk hN P pl (by rw [hparts, hPfst]; rfl) hPdisj hProot hrest 4 []
    hfilt ?_ ?_ (by simp) ?_ hcerts
  · intro x hx h0 hw
    exact absurd (four_le_weight hred hx h0) (by omega)
  · rintro - x hx wx ⟨a, ha, i, hi, hxi⟩
    exact le_subL ha (hPclosed a ha x hx wx ⟨i, hi, hxi⟩)
  · cases hc : e.info.cap with
    | none => exact Or.inl (hcapN hc)
    | some c =>
      right
      refine ⟨c, hcapS c hc, ?_⟩
      rw [hc] at hcapA
      simp only [decide_eq_true_eq] at hcapA
      calc _ ≤ (by classical exact (Finset.univ.filter fun y : ι → Letter =>
              y ∈ D ∧ weight y = 4 ∧ ∀ b ∈ Mb, ∀ i ∈ bsites b, y i = 0).card) := by
            apply Finset.card_le_card
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            refine ⟨hy.1, hy.2.1, fun b hb i hi => ?_⟩
            obtain ⟨a, ha, hia⟩ := mem_sitesU.mp ((hMb b hb).2 i hi)
            exact hy.2.2 a ha i hia
        _ = (C.map fun b => 3 * b.1.lines).sum := F.count_avoiding hred Mb C hMbC
        _ = 3 * ((C.map Sigma.fst).map BlockType.lines).sum := by
            rw [List.map_map, List.sum_map_mul_left]
            rfl
        _ = 3 * (((layoutOf F root).others.diff (ms.flatMap Mark.blocks)).map
              BlockType.lines).sum := by
            rw [(hCmap.map _).sum_eq]
        _ ≤ 3 * c := by omega

/-- **An all-marked system bounds every code whose layout it covers.** -/
theorem allMarked_sound [Fintype D] (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    {it : ITab} (e : Entry) (hit : itabOK e.sys.N it = true)
    (hchk : checkSys it e.sys e.certs = true) (hN : e.sys.N = Fintype.card ι)
    (hok : e.ok = true) (happ : e.info.allMarked (layoutOf F root) = true) :
    ∀ sg k, k < e.sys.N / 2 → 0 ≤ Lcode D root e.sys.N sg k := by
  classical
  cases hm : e.info.marks with
  | nil => simp [Meta.allMarked, hm] at happ
  | cons m0 ms =>
  simp only [Meta.allMarked, hm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at happ
  obtain ⟨⟨⟨⟨⟨⟨hmin6, hexcl⟩, hcapn⟩, hroot⟩, hblk⟩, hsub⟩, hsub'⟩ := happ
  obtain ⟨p0, ps, pl, hparts, hp0, hps, hrest, hfilt, hcapN, -, hcerts⟩ := Entry.ok_spec hok hm
  obtain ⟨P, Mb, C, hPfst, hPdisj, hProot, -, hMbC, hMb, hCmap⟩ :=
    exists_layout_parts hD F root hp0 hps hroot hblk (subBag_iff.mp hsub)
  have hC : C = [] := by
    have hperm : (layoutOf F root).others.Perm (ms.flatMap Mark.blocks) :=
      (subBag_iff.mp hsub').antisymm (subBag_iff.mp hsub)
    have hnil : (layoutOf F root).others.diff (ms.flatMap Mark.blocks) = [] := by
      rw [← Multiset.coe_eq_zero, ← Multiset.coe_sub, Multiset.coe_eq_coe.mpr hperm, tsub_self]
    rw [hnil] at hCmap
    exact List.map_eq_nil_iff.mp (List.perm_nil.mp hCmap)
  subst hC
  have hex : e.info.excl = [] := List.isEmpty_iff.mp hexcl
  rw [hmin6, hex] at hfilt
  refine assemble hD hit hchk hN P pl (by rw [hparts, hPfst]; rfl) hPdisj hProot hrest 6 []
    hfilt ?_ (fun h => absurd h (by norm_num)) (by simp) ?_ hcerts
  · intro x hx h0 hw
    obtain ⟨b, hb, hxb⟩ := F.complete x hx (weight_eq_four hred hx h0 hw)
    have hbM : b ∈ Mb := by simpa using hMbC.mem_iff.mpr hb
    exact (hMb b hbM).1 hxb
  · exact Or.inl (hcapN (Option.isNone_iff_eq_none.mp hcapn))

/-- **The two systems for a lone `D₄` bound every code with that layout.** Either a
weight-six word avoids the root's block (mark it: `loneW6`) or none does (`loneFree`). -/
theorem lone_sound [Fintype D] (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    {it : ITab} (e₁ e₂ : Entry) (hit : itabOK (Fintype.card ι) it = true)
    (hchk₁ : checkSys it e₁.sys e₁.certs = true) (hchk₂ : checkSys it e₂.sys e₂.certs = true)
    (hN₁ : e₁.sys.N = Fintype.card ι) (hN₂ : e₂.sys.N = Fintype.card ι)
    (hok₁ : e₁.ok = true) (hok₂ : e₂.ok = true) (hm₁ : e₁.info = loneW6) (hm₂ : e₂.info = loneFree)
    (hl : layoutOf F root = lone) :
    ∀ sg k, k < Fintype.card ι / 2 → 0 ≤ Lcode D root (Fintype.card ι) sg k := by
  classical
  have hroot : (layoutOf F root).root = some (.d 2) := by rw [hl]; rfl
  have hothers : (layoutOf F root).others = [] := by rw [hl]; rfl
  obtain ⟨rb, hfind, hrbt⟩ : ∃ rb, F.blocks.find? (fun b => decide (root ∈ bsites b)) = some rb ∧
      rb.1 = .d 2 := by
    simp only [layoutOf, Option.map_eq_some_iff] at hroot
    exact hroot
  have hrb : rb ∈ F.blocks := List.mem_of_find?_eq_some hfind
  have hr : root ∈ bsites rb := by simpa using List.find?_some hfind
  have hall : ∀ b ∈ F.blocks, b = rb := by
    intro b hb
    have hrb' : root ∈ bsites b := by
      by_contra h
      have hmem : b ∈ F.blocks.filter fun b => decide (root ∉ bsites b) :=
        List.mem_filter.mpr ⟨hb, by simpa using h⟩
      simp only [layoutOf, List.map_eq_nil_iff] at hothers
      rw [hothers] at hmem
      simp at hmem
    exact BlockFamily.eq_of_mem hb hrb hrb' hr
  have h4rb : ∀ x ∈ D, x ≠ 0 → weight x < 6 → x ∈ bcode rb := by
    intro x hx h0 hw
    obtain ⟨b, hb, hxb⟩ := F.complete x hx (weight_eq_four hred hx h0 hw)
    rwa [hall b hb] at hxb
  by_cases hw6 : ∃ x ∈ D, weight x = 6 ∧ ∀ i ∈ bsites rb, x i = 0
  · obtain ⟨x, hx, wx, hxv⟩ := hw6
    have hm : e₁.info.marks = .blk (.d 2) :: [.w6] := by rw [hm₁]; rfl
    obtain ⟨p0, ps, pl, hparts, hp0, hps, hrest, hfilt, hcapN, -, hcerts⟩ := Entry.ok_spec hok₁ hm
    obtain ⟨p1, rfl, hp1⟩ : ∃ p1, ps = [p1] ∧ linePartOK false p1 = true := by
      cases hps with
      | cons h1 h2 =>
        cases h2
        exact ⟨_, rfl, h1⟩
    obtain ⟨P0, hs0, hsub0, hg0⟩ :=
      exists_rootPart hD F hrb hr (p := p0) (by rw [hrbt]; exact hp0)
    obtain ⟨P1, hs1⟩ := exists_linePart hD hx wx hp1
    rw [hm₁] at hfilt hcapN
    rw [← hN₁]
    refine assemble hD (by rw [hN₁]; exact hit) hchk₁ hN₁ [⟨p0, P0⟩, ⟨p1, P1⟩] pl
      (by rw [hparts]; rfl) ?_ ⟨by simp, by simpa [hs0] using hr, hg0⟩ hrest 6 [] hfilt ?_
      (fun h => absurd h (by norm_num)) (by simp) (Or.inl (hcapN rfl)) hcerts
    · refine List.pairwise_pair.mpr ?_
      rw [Finset.disjoint_left]
      intro i hi hi'
      rw [hs0] at hi
      exact (hs1 i).mp hi' (hxv i hi)
    · intro y hy h0 hw
      have := h4rb y hy h0 hw
      rw [← hsub0] at this
      exact le_subL (a := ⟨p0, P0⟩) List.mem_cons_self this
  · have hm : e₂.info.marks = [.blk (.d 2)] := by rw [hm₂]; rfl
    obtain ⟨p0, ps, pl, hparts, hp0, hps, hrest, hfilt, hcapN, -, hcerts⟩ := Entry.ok_spec hok₂ hm
    cases hps
    obtain ⟨P0, hs0, hsub0, hg0⟩ :=
      exists_rootPart hD F hrb hr (p := p0) (by rw [hrbt]; exact hp0)
    rw [hm₂] at hfilt hcapN
    rw [← hN₂]
    refine assemble hD (by rw [hN₂]; exact hit) hchk₂ hN₂ [⟨p0, P0⟩] pl
      (by rw [hparts]; rfl) (List.pairwise_singleton _ _) ⟨by simp, by simpa [hs0] using hr, hg0⟩
      hrest 6 _ hfilt ?_ (fun h => absurd h (by norm_num)) ?_ (Or.inl (hcapN rfl)) hcerts
    · intro y hy h0 hw
      have := h4rb y hy h0 hw
      rw [← hsub0] at this
      exact le_subL (a := ⟨p0, P0⟩) List.mem_cons_self this
    · intro ex hex x hx ht hw
      simp only [loneFree, List.mem_singleton] at hex
      subst hex
      exfalso
      apply hw6
      simp only [Excl.test, Bool.and_eq_true, beq_iff_eq] at ht
      rw [FilterAux.sumN_append, List.getLast?_concat] at ht
      obtain ⟨h6, hl6⟩ := ht
      have hw6' := Option.some_injective _ hl6
      have hsN : sumN [wtOn (Finset.univ \ sitesU [(⟨p0, P0⟩ : Σ p : Part, LocalPart D p)]) x] =
          wtOn (Finset.univ \ sitesU [(⟨p0, P0⟩ : Σ p : Part, LocalPart D p)]) x := by simp [sumN]
      refine ⟨x, hx, by omega, fun i hi => ?_⟩
      apply eq_zero_of_wtOn (S := Finset.univ \ sitesU [(⟨p0, P0⟩ : Σ p : Part, LocalPart D p)])
        (by omega) i
      intro hi'
      exact (Finset.mem_sdiff.mp hi').2 (mem_sitesU.mpr
        ⟨⟨p0, P0⟩, List.mem_singleton_self _, show i ∈ P0.sites by rw [hs0]; exact hi⟩)

/-- **Direct coverage.** If every layout on `N` sites has a direct entry or is
skipped, and every entry passes, a reduced code whose layout is not skipped has
`L_{s,k} ≥ 0`. -/
theorem direct_cover [Fintype D] (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    {it : ITab} (es : List Entry) (skip : Layout → Bool)
    (hit : itabOK (Fintype.card ι) it = true)
    (hchk : ∀ e ∈ es, checkSys it e.sys e.certs = true)
    (hN : ∀ e ∈ es, e.sys.N = Fintype.card ι) (hok : ∀ e ∈ es, e.ok = true)
    (hcov : coverExcept (Fintype.card ι) (es.map Entry.info) skip = true)
    (hskip : ∀ ℓ ℓ' : Layout, ℓ.root = ℓ'.root → ℓ.others.Perm ℓ'.others → skip ℓ = skip ℓ')
    (hnot : skip (layoutOf F root) = false) :
    ∀ sg k, k < Fintype.card ι / 2 → 0 ≤ Lcode D root (Fintype.card ι) sg k := by
  obtain ⟨ℓ, hℓ, hr, hp⟩ := layout_mem_cases F root
  have hskipℓ : skip ℓ = false := by rw [hskip ℓ (layoutOf F root) hr hp]; exact hnot
  unfold coverExcept at hcov
  have h1 := List.all_eq_true.mp hcov ℓ hℓ
  rw [hskipℓ, Bool.or_false] at h1
  obtain ⟨μ, hμ, happ⟩ := List.any_eq_true.mp h1
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hμ
  have happ' : e.info.applies (layoutOf F root) = true := by
    rwa [← Meta.applies_perm e.info hr hp]
  have h2 := direct_sound hD hred F root e (by rw [hN e he]; exact hit) (hchk e he) (hN e he)
    (hok e he) happ'
  rw [hN e he] at h2
  exact h2

end Bound27
