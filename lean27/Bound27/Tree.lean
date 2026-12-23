import Bound27.Marked
import Bound27.SixWords
import Bound27.TreeAux8

/-!
# Case trees for a root in no tetrad

At a node (a design at the root, the other blocks as marks) the node's system
excludes some types of weight-six words through the root (`.exact tau`, sparing
the marked subcode). If a word `z` of such a type lies outside the marked
subcode, the code realizes a child node instead: the design grows by `z` and by
the blocks `z` meets. `placements` lists every way `z` can sit, after the
normalizations (`z` is one at the root and at its sites outside every mark, and
it is in normal form on each block it meets, `normal_form`). For each placement a
certificate (`PCert`) names the child and shows that the child's design spans the
same subspace, up to an order of the sites.

At the top (the root alone and the blocks) the split is over every type of
weight-six word through the root (`rootTypes`); with no such word, the systems
with the exclusion `no6` apply. A word meeting no block opens a *free* branch:
there no weight-six word through the root meets a block, and the nodes may
exclude every type that does (`standingOK`).

Everything here is decided by the kernel from the exported trees, except the
theorems.
-/

namespace Bound27
open Theory.HermitianCode Check Design

/-! ## Enumerations -/

/-- The words of length `m` over `{0, 1, 2, 3}` with exactly `w` nonzero letters. -/
def wordsW : ℕ → ℕ → List (List ℕ)
  | 0, w => if w = 0 then [[]] else []
  | m + 1, w => (wordsW m w).map (0 :: ·) ++
      if w = 0 then [] else [1, 2, 3].flatMap fun a => (wordsW m (w - 1)).map (a :: ·)

/-- Words on consecutive groups of sizes `dims` with the weights `ws` on them. -/
def groupWords : List ℕ → List ℕ → List (List ℕ)
  | [], [] => [[]]
  | d :: ds, w :: ws => (wordsW d w).flatMap fun a => (groupWords ds ws).map (a ++ ·)
  | _, _ => []

/-- The kind and number of blocks of a non-root mark. -/
def Mark.kind : Mark → Option (BlockType × ℕ)
  | .blk t => some (t, 1)
  | .merged t m => some (t, m)
  | _ => none

/-- Lists `replicate j₁ h₁ ++ replicate j₂ h₂ ++ ⋯` over `hs = [h₁, h₂, …]` with
`∑ jᵢ ≤ c` and `∑ jᵢ hᵢ = w`: the sorted lists of numbers of sites met on the blocks of
one mark. -/
def splitsOf : List ℕ → ℕ → ℕ → List (List ℕ)
  | [], _, w => if w = 0 then [[]] else []
  | h :: hs, c, w => (List.range (c + 1)).flatMap fun j =>
      if j * h ≤ w then (splitsOf hs (c - j) (w - j * h)).map (List.replicate j h ++ ·) else []

/-- For each other mark with weight `w` on it, a list of numbers of sites met. -/
def meetChoices : List Mark → List ℕ → List (List (List ℕ))
  | [], [] => [[]]
  | m :: ms, w :: ws => match m.kind with
      | some (t, c) => (splitsOf (hits t) c w).flatMap fun hs =>
          (meetChoices ms ws).map (hs :: ·)
      | none => []
  | _, _ => []

/-- The marks left when `js[i]` blocks of the `i`-th mark are met. -/
def leftMarks : List Mark → List ℕ → List Mark
  | [], _ => []
  | ms, [] => ms
  | m :: ms, j :: js =>
      (match m.kind with
       | some (t, c) => if c - j = 0 then [] else if c - j = 1 then [Mark.blk t]
           else [Mark.merged t (c - j)]
       | none => [m]) ++ leftMarks ms js

/-! ## Placements -/

/-- A row on `total` sites: `r` from site `off` on, zero elsewhere. -/
def padRow (total off : ℕ) (r : List ℕ) : List ℕ :=
  List.replicate off 0 ++ r ++ List.replicate (total - off - r.length) 0

/-- A placement: rows on the new standard sites (the design's, the met blocks', then the
word) and the marks left. -/
structure Placement where
  rows : List (List ℕ)
  left : List Mark

/-- The blocks met, in order: each mark's met blocks with their numbers of sites met. -/
def usedBlocks (others : List Mark) (meets : List (List ℕ)) : List (BlockType × ℕ) :=
  (others.zip meets).flatMap fun q =>
    match q.1.kind with
    | some (t, _) => q.2.map fun h => (t, h)
    | none => []

/-- The placement of the word `v` on the design's sites, normal forms on the blocks met
(`meets`), and ones on `fresh` further sites. -/
def placeOf (dims : List ℕ) (drows : List (List ℕ)) (others : List Mark) (v : List ℕ)
    (meets : List (List ℕ)) (fresh : ℕ) : Placement :=
  let used := usedBlocks others meets
  let n0 := sumN dims
  let sizes := used.map (·.1.size)
  let total := n0 + sizes.sum + fresh
  let offs := sizes.scanl (· + ·) n0
  let z := v ++ used.flatMap (fun q => rep q.1 q.2) ++ List.replicate fresh 1
  ⟨drows.map (padRow total 0) ++
      (used.zip offs).flatMap (fun q => (blockRows q.1.1).map (padRow total q.2)) ++ [z],
   leftMarks others (meets.map List.length)⟩

/-- Every placement of a word of type `tau` (weights on the design's groups, on the other
marks, on the rest), one at the root, orthogonal to the rows, fitting in `N` sites with
the blocks left. -/
def placements (N : ℕ) (dims : List ℕ) (drows : List (List ℕ)) (others : List Mark)
    (tau : List ℕ) : List Placement :=
  let g := dims.length
  (groupWords dims (tau.take g)).flatMap fun v =>
    if v.head? = some 1 then
      (meetChoices others ((tau.drop g).take others.length)).filterMap fun meets =>
        let P := placeOf dims drows others v meets (tau.getLastD 0)
        if (P.rows.getLastD []).length + (P.left.map Mark.size).sum ≤ N &&
            P.rows.dropLast.all (fun r => inner4 r (P.rows.getLastD []) == 0) then some P
        else none
    else []

/-! ## Certificates -/

/-- `∑ cs[r] · rows[r]` on `n` sites. -/
def lin (n : ℕ) (cs : List ℕ) (rows : List (List ℕ)) : List ℕ :=
  (List.range n).map fun j => (cs.zip rows).foldl (fun acc q => acc ^^^ mul4 q.1 (q.2.getD j 0)) 0

/-- The row with its sites taken in the order `order`. -/
def permute (order : List ℕ) (r : List ℕ) : List ℕ := order.map (r.getD · 0)

/-- A child node and the change of basis to its design. -/
structure PCert where
  child : ℕ
  order : List ℕ
  fwd : List (List ℕ)
  bwd : List (List ℕ)

/-- The child's design `dd` and the placement's rows, with the sites in the order `order`,
span the same subspace: each row of either is a combination of the other's rows. -/
def PCert.ok (c : PCert) (P : Placement) (dd : Data) : Bool :=
  let n := sumN dd.dims
  let Q := P.rows.map (permute c.order)
  P.rows.all (·.length == n) && c.order.length == n &&
  (List.range n).all (c.order.contains ·) && c.order.head? == some 0 &&
  (c.fwd ++ c.bwd).all (·.all (· < 4)) &&
  c.fwd.length == dd.rows.length && (dd.rows.zip c.fwd).all (fun q => lin n q.2 Q == q.1) &&
  c.bwd.length == Q.length && (Q.zip c.bwd).all (fun q => lin n q.2 dd.rows == q.1)

/-! ## Nodes -/

/-- A node: its design (an index into the list of designs), other marks, whether it lies in
a free branch, its system (an index into the list of systems) and its splits: a word type
and one certificate for each of its placements. -/
structure TNode where
  des : ℕ
  others : List Mark
  free : Bool
  sys : ℕ
  splits : List (List ℕ × List PCert)

/-- The block types with normal forms for a weight-six word through the root (`normal_form`). -/
def nfType : BlockType → Bool
  | .d 2 | .d 3 | .d 4 | .d 5 | .e5 | .e7 => true
  | _ => false

/-- Every other mark is blocks of a type with normal forms. -/
def nfMarks (others : List Mark) : Bool := others.all fun m => m.kind.any fun q => nfType q.1

/-- An exclusion that holds throughout a free branch: weight-six words through the root
that meet a block. -/
def standingOK (dims : List ℕ) (others : List Mark) : Excl → Bool
  | .exact w => w.length == dims.length + others.length + 1 && w.head? == some 1 &&
      w.sum == 6 && ((w.drop dims.length).take others.length).any (· != 0)
  | .avoid => dims.length == 2 && !others.isEmpty
  | _ => false

/-- Every combination of the rows, on `n` sites. -/
def spanList (n : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [List.replicate n 0]
  | r :: rs => (spanList n rs).flatMap fun w =>
      [0, 1, 2, 3].map fun c => List.zipWith (fun a b => mul4 c a ^^^ b) r w

/-- The numbers of nonzero letters on consecutive groups of sizes `dims`. -/
def groupWts : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | d :: ds, w => ((w.take d).countP (· != 0)) :: groupWts ds (w.drop d)

/-- An exclusion split at the node: every type it names has a split; one that does not
spare the marked subcode needs no other marks and no word of the design of that type. -/
def splitExclOK (dd : Data) (others : List Mark) (taus : List (List ℕ)) (ex : Excl × Bool) :
    Bool :=
  (match ex.1 with
   | .exact w => taus.contains w
   | .unpaired => dd.dims == [1, 5] && others.isEmpty && taus.contains [1, 1, 4]
   | _ => false) &&
  (ex.2 || (others.isEmpty && (spanList (sumN dd.dims) dd.rows).all fun w =>
    !ex.1.test (groupWts dd.dims w ++ [0])))

/-- The checks of node `i`. `designs` pairs each design with its root part. -/
def TNode.ok (N : ℕ) (designs : List (Data × Part)) (es : List DEntry) (nodes : List TNode)
    (i : ℕ) (tn : TNode) : Bool :=
  match designs[tn.des]?, es[tn.sys]? with
  | some (dd, p), some e =>
    e.ok && e.info.minimum == 6 && e.info.others == tn.others && nfMarks tn.others &&
    (e.sys.parts.head?.any fun p₀ =>
      p₀.dims == p.dims && p₀.keys == p.keys && p₀.counts == p.counts) &&
    dd.dims.head? == some 1 &&
    e.info.excl.all (fun ex => (tn.free && standingOK dd.dims tn.others ex.1) ||
      splitExclOK dd tn.others (tn.splits.map (·.1)) ex) &&
    tn.splits.all fun s =>
      s.1.length == dd.dims.length + tn.others.length + 1 && s.1.head? == some 1 &&
      s.1.sum == 6 &&
      let P := placements N dd.dims dd.rows tn.others s.1
      P.length == s.2.length && (P.zip s.2).all fun q =>
        decide (i < q.2.child) && match nodes[q.2.child]? with
          | none => false
          | some ch => ch.free == tn.free && ch.others == q.1.left &&
              (designs[ch.des]?.any fun d => q.2.ok q.1 d.1)
  | _, _ => false

def treeOK (N : ℕ) (designs : List (Data × Part)) (es : List DEntry) (nodes : List TNode) :
    Bool :=
  nodes.zipIdx.all fun q => q.1.ok N designs es nodes q.2

/-! ## The top -/

/-- Compositions of `w` into `k` parts. -/
def compositions : ℕ → ℕ → List (List ℕ)
  | 0, w => if w = 0 then [[]] else []
  | k + 1, w => (List.range (w + 1)).flatMap fun a => (compositions k (w - a)).map (a :: ·)

/-- The types of a weight-six word through the root at the top: one at the root, then the
weights on the other marks and on the rest. -/
def rootTypes (others : List Mark) : List (List ℕ) :=
  (compositions (others.length + 1) 5).map (1 :: ·)

/-- The top of a tree: the blocks as marks, the systems with no weight-six word through
the root (`[i]`: exclusion `no6`; `[i, j]`: `no6` and `free6`, and the same with such a
word marked), and a split over every type of weight-six word through the root. -/
structure TTop where
  others : List Mark
  noSix : List ℕ
  splits : List (List ℕ × List PCert)

def TTop.ok (N : ℕ) (designs : List (Data × Part)) (es₀ : List Entry) (nodes : List TNode)
    (top : TTop) : Bool :=
  let sys (i : ℕ) (marks : List Mark) (ex : List (Excl × Bool)) : Bool :=
    es₀[i]?.any fun e => e.ok && e.info.marks == marks && e.info.minimum == 6 &&
      e.info.cap.isNone && e.info.excl == ex
  (match top.noSix with
   | [i] => sys i (.s1 :: top.others) [(.no6, false)]
   | [i, j] => sys i (.s1 :: top.others) [(.no6, false), (.free6, false)] &&
       sys j (.s1 :: top.others ++ [.w6]) [(.no6, false)]
   | _ => false) &&
  nfMarks top.others &&
  (rootTypes top.others).all fun tau => top.splits.any fun s => s.1 == tau &&
    let P := placements N [1] [] top.others tau
    P.length == s.2.length && (P.zip s.2).all fun q =>
      match nodes[q.2.child]? with
      | none => false
      | some ch =>
          ch.free == (!top.others.isEmpty && ((tau.drop 1).dropLast.all (· == 0))) &&
          ch.others == q.1.left && (designs[ch.des]?.any fun d => q.2.ok q.1 d.1)

/-! ## Soundness -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-- The hypothesis of a free branch: no weight-six word through the root meets a block. -/
def FreeHyp (D : Code ι) (root : ι) (bs : List (Σ t : BlockType, Embed t.size ι)) : Prop :=
  ∀ x ∈ D, weight x = 6 → x root ≠ 0 → ∀ b ∈ bs, ∀ i ∈ bsites b, x i = 0

/-! ### Lemmas for the proofs

The lemmas about the definitions of this file. The other lemmas are in
`TreeAux1`–`TreeAux8`, which this file imports.
-/

namespace TreeProof
open DesignAux LayoutAux TreeAux
set_option linter.unusedSectionVars false

/-! #### Enumerations -/

theorem mem_wordsW : ∀ (v : List ℕ), (∀ a ∈ v, a < 4) → v ∈ wordsW v.length (v.countP (· != 0))
  | [], _ => by simp [wordsW]
  | a :: v, h => by
    have ih := mem_wordsW v (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha : a < 4 := h a List.mem_cons_self
    rw [List.length_cons, wordsW, List.countP_cons]
    by_cases h0 : a = 0
    · subst h0
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false, add_zero]
      exact List.mem_append_left _ (List.mem_map_of_mem ih)
    · have h1 : (a != 0) = true := by simpa using h0
      rw [if_pos h1]
      refine List.mem_append_right _ ?_
      rw [if_neg (by omega), Nat.add_sub_cancel, List.mem_flatMap]
      refine ⟨a, by simp; omega, List.mem_map_of_mem ih⟩

theorem mem_groupWords : ∀ (dims v : List ℕ), v.length = sumN dims → (∀ a ∈ v, a < 4) →
    v ∈ groupWords dims (groupWts dims v)
  | [], v, h, _ => by
    have : v = [] := List.eq_nil_of_length_eq_zero h
    subst this
    simp [groupWords, groupWts]
  | d :: ds, v, h, h4 => by
    have hs : sumN (d :: ds) = d + sumN ds := rfl
    simp only [groupWts, groupWords, List.mem_flatMap, List.mem_map]
    have hlt : (v.take d).length = d := by rw [List.length_take]; omega
    refine ⟨v.take d, ?_, v.drop d, mem_groupWords ds (v.drop d) (by rw [List.length_drop]; omega)
      (fun a ha => h4 a (List.mem_of_mem_drop ha)), List.take_append_drop d v⟩
    have := mem_wordsW (v.take d) (fun a ha => h4 a (List.mem_of_mem_take ha))
    rwa [hlt] at this

theorem groupWts_eq_FP : ∀ (ds : List ℕ) (off : ℕ) (v : List ℕ) (S : Finset ℕ),
    v.length = sumN ds → (∀ j < v.length, (off + j ∈ S ↔ v.getD j 0 ≠ 0)) →
    groupWts ds v = FP ds off S
  | [], _, _, _, _, _ => rfl
  | d :: ds, off, v, S, hl, h => by
    have hs : sumN (d :: ds) = d + sumN ds := rfl
    simp only [groupWts, FP]
    congr 1
    · have hlt : (v.take d).length = d := by rw [List.length_take]; omega
      rw [countP_eq_card (v.take d) off S ?_, hlt]
      intro j hj
      rw [hlt] at hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]
      exact h j (by omega)
    · refine groupWts_eq_FP ds (off + d) (v.drop d) S (by rw [List.length_drop]; omega) ?_
      intro j hj
      rw [List.length_drop] at hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
        show off + d + j = off + (d + j) by omega]
      exact h (d + j) (by omega)

theorem mem_splitsOf (f : ℕ → ℕ) : ∀ (hs : List ℕ) (c : ℕ), (hs.map f).sum ≤ c →
    hs.flatMap (fun h => List.replicate (f h) h) ∈ splitsOf hs c (hs.map fun h => f h * h).sum
  | [], c, _ => by simp [splitsOf]
  | h :: hs, c, hc => by
    simp only [List.map_cons, List.sum_cons] at hc ⊢
    simp only [splitsOf, List.flatMap_cons, List.mem_flatMap, List.mem_range]
    refine ⟨f h, by omega, ?_⟩
    rw [if_pos (by omega)]
    refine List.mem_map.mpr ⟨_, ?_, rfl⟩
    have := mem_splitsOf f hs (c - f h) (by omega)
    rwa [show f h * h + (hs.map fun h => f h * h).sum - f h * h =
      (hs.map fun h => f h * h).sum by omega]

theorem mem_splitsOf_canon (hs l : List ℕ) (c : ℕ) (hl : l = canon hs l) (hc : l.length ≤ c) :
    l ∈ splitsOf hs c l.sum := by
  have hl' : l = hs.flatMap fun h => List.replicate (l.count h) h := hl
  have h1 := mem_splitsOf (fun h => l.count h) hs c (by
    rw [← length_flatMap_replicate, ← hl']; exact hc)
  rw [← sum_flatMap_replicate, ← hl'] at h1
  exact h1

theorem mem_compositions : ∀ (l : List ℕ), l ∈ compositions l.length l.sum
  | [] => by simp [compositions]
  | a :: l => by
    simp only [List.length_cons, List.sum_cons, compositions, List.mem_flatMap, List.mem_range,
      List.mem_map]
    refine ⟨a, by omega, l, ?_, rfl⟩
    rw [show a + l.sum - a = l.sum by omega]
    exact mem_compositions l

/-! #### Marks -/

theorem kind_eq {m : Mark} (hm : m.isBlocks = true) : m.kind = some (m.btype, m.blocks.length) := by
  cases m <;> simp_all [Mark.kind, Mark.isBlocks, Mark.btype, Mark.blocks]

theorem nfMarks_spec {others : List Mark} (h : nfMarks others = true) :
    ∀ m ∈ others, m.isBlocks = true ∧ NFT m.btype := by
  intro m hm
  have h1 := List.all_eq_true.mp h m hm
  cases m with
  | blk t =>
    refine ⟨rfl, ?_⟩
    simp only [Mark.kind, Option.any_some] at h1
    show NFT t
    rcases t with k | _ | _
    · rcases k with _ | _ | _ | _ | _ | _ | k <;> simp_all [nfType, NFT]
    · simp [NFT]
    · simp [NFT]
  | merged t k =>
    refine ⟨rfl, ?_⟩
    simp only [Mark.kind, Option.any_some] at h1
    show NFT t
    rcases t with k | _ | _
    · rcases k with _ | _ | _ | _ | _ | _ | k <;> simp_all [nfType, NFT]
    · simp [NFT]
    · simp [NFT]
  | s1 => simp [Mark.kind] at h1
  | w6 => simp [Mark.kind] at h1

theorem isBlocks_of_nfMarks {others : List Mark} (h : nfMarks others = true) :
    ∀ m ∈ others, m.isBlocks = true := fun m hm => (nfMarks_spec h m hm).1

theorem mem_meetChoices :
    ∀ (ms : List Mark) (parts : List (List ((Σ t : BlockType, Embed t.size ι) × ℕ) ×
      List (Σ t : BlockType, Embed t.size ι))),
    List.Forall₂ MarkOK ms parts → (∀ m ∈ ms, m.isBlocks = true) →
    parts.map (fun q => q.1.map (·.2)) ∈ meetChoices ms (parts.map fun q => (q.1.map (·.2)).sum)
  | [], [], _, _ => by simp [meetChoices]
  | m :: ms, q :: parts, List.Forall₂.cons hmq h2, hb => by
    have ih := mem_meetChoices ms parts h2 (fun m' hm' => hb m' (List.mem_cons_of_mem _ hm'))
    have hk := kind_eq (hb m List.mem_cons_self)
    simp only [List.map_cons, meetChoices, hk, List.mem_flatMap, List.mem_map]
    refine ⟨q.1.map (·.2), ?_, _, ih, rfl⟩
    refine mem_splitsOf_canon _ _ _ hmq.2.1 ?_
    rw [List.length_map]
    exact hmq.2.2.1

theorem usedBlocks_eq :
    ∀ (ms : List Mark) (parts : List (List ((Σ t : BlockType, Embed t.size ι) × ℕ) ×
      List (Σ t : BlockType, Embed t.size ι))),
    List.Forall₂ MarkOK ms parts → (∀ m ∈ ms, m.isBlocks = true) →
    usedBlocks ms (parts.map fun q => q.1.map (·.2)) =
      (parts.map (·.1)).flatten.map fun x => (x.1.1, x.2)
  | [], [], _, _ => rfl
  | m :: ms, q :: parts, List.Forall₂.cons hmq h2, hb => by
    have ih := usedBlocks_eq ms parts h2 (fun m' hm' => hb m' (List.mem_cons_of_mem _ hm'))
    have hk := kind_eq (hb m List.mem_cons_self)
    unfold usedBlocks at ih ⊢
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, hk, List.flatten_cons,
      List.map_append, ih]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply, (hmq.1 x hx).1]

theorem leftMarks_spec :
    ∀ (ms : List Mark) (parts : List (List ((Σ t : BlockType, Embed t.size ι) × ℕ) ×
      List (Σ t : BlockType, Embed t.size ι))),
    List.Forall₂ MarkOK ms parts → (∀ m ∈ ms, m.isBlocks = true) →
    (leftMarks ms (parts.map fun q => q.1.length)).flatMap Mark.blocks =
        (parts.map (·.2)).flatten.map (·.1) ∧
      ((leftMarks ms (parts.map fun q => q.1.length)).map Mark.size).sum =
        ((parts.map (·.2)).flatten.map (·.1.size)).sum
  | [], [], _, _ => by simp [leftMarks]
  | m :: ms, q :: parts, List.Forall₂.cons hmq h2, hb => by
    obtain ⟨ih1, ih2⟩ := leftMarks_spec ms parts h2 (fun m' hm' => hb m' (List.mem_cons_of_mem _ hm'))
    have hk := kind_eq (hb m List.mem_cons_self)
    have hq2 := hmq.2.2.2
    have hsz : (q.2.map (·.1.size)).sum = (m.blocks.length - q.1.length) * m.btype.size := by
      have : q.2.map (·.1.size) = (q.2.map (·.1)).map BlockType.size := by rw [List.map_map]; rfl
      rw [this, hq2, List.map_replicate, List.sum_replicate, smul_eq_mul]
    simp only [List.map_cons, leftMarks, hk, List.flatMap_append, List.flatten_cons,
      List.map_append, List.sum_append, ih1, ih2]
    refine ⟨?_, ?_⟩
    · congr 1
      rw [hq2]
      split_ifs with h0 h1
      · rw [h0]; rfl
      · rw [h1]; rfl
      · simp [Mark.blocks]
    · congr 1
      rw [hsz]
      split_ifs with h0 h1
      · rw [h0]; simp
      · rw [h1]; simp [Mark.size]
      · simp [Mark.size]

/-! #### Placements -/

theorem placeOf_rows (dims : List ℕ) (drows : List (List ℕ)) (others : List Mark) (v : List ℕ)
    (meets : List (List ℕ)) (fresh : ℕ) :
    (placeOf dims drows others v meets fresh).rows =
      drows.map (padRow (sumN dims + ((usedBlocks others meets).map (·.1.size)).sum + fresh) 0) ++
      ((usedBlocks others meets).zip (((usedBlocks others meets).map (·.1.size)).scanl (· + ·)
        (sumN dims))).flatMap (fun q => (blockRows q.1.1).map
          (padRow (sumN dims + ((usedBlocks others meets).map (·.1.size)).sum + fresh) q.2)) ++
      [v ++ (usedBlocks others meets).flatMap (fun q => rep q.1 q.2) ++ List.replicate fresh 1] :=
  rfl

theorem placeOf_left (dims : List ℕ) (drows : List (List ℕ)) (others : List Mark) (v : List ℕ)
    (meets : List (List ℕ)) (fresh : ℕ) :
    (placeOf dims drows others v meets fresh).left = leftMarks others (meets.map List.length) := rfl

theorem mem_placements {N : ℕ} {dims : List ℕ} {drows : List (List ℕ)} {others : List Mark}
    {tau v : List ℕ} {meets : List (List ℕ)}
    (hv : v ∈ groupWords dims (tau.take dims.length)) (hv1 : v.head? = some 1)
    (hm : meets ∈ meetChoices others ((tau.drop dims.length).take others.length))
    (hfit : ((placeOf dims drows others v meets (tau.getLastD 0)).rows.getLastD []).length +
      ((placeOf dims drows others v meets (tau.getLastD 0)).left.map Mark.size).sum ≤ N)
    (horth : ∀ r ∈ (placeOf dims drows others v meets (tau.getLastD 0)).rows.dropLast,
      inner4 r ((placeOf dims drows others v meets (tau.getLastD 0)).rows.getLastD []) = 0) :
    placeOf dims drows others v meets (tau.getLastD 0) ∈ placements N dims drows others tau := by
  unfold placements
  simp only [List.mem_flatMap]
  refine ⟨v, hv, ?_⟩
  rw [if_pos hv1, List.mem_filterMap]
  refine ⟨meets, hm, ?_⟩
  have h2 : (placeOf dims drows others v meets (tau.getLastD 0)).rows.dropLast.all
      (fun r => inner4 r ((placeOf dims drows others v meets (tau.getLastD 0)).rows.getLastD [])
        == 0) = true := by
    rw [List.all_eq_true]
    intro r hr
    rw [horth r hr]
    rfl
  simp only [h2, Bool.and_true, decide_eq_true hfit, if_true]

/-! #### Certificates -/

theorem permute_lt (order r : List ℕ) (hr : ∀ a ∈ r, a < 4) : ∀ a ∈ permute order r, a < 4 := by
  intro a ha
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
  rw [List.getD_eq_getElem?_getD]
  cases h : r[j]? with
  | none => simp
  | some b => exact hr b (List.mem_of_getElem? h)

theorem spanV_le_of_lin {n : ℕ} {A B : List (List ℕ)} {cs : List (List ℕ)}
    (hcl : cs.length = A.length) (hc : ∀ l ∈ cs, ∀ c ∈ l, c < 4) (hB : ∀ r ∈ B, ∀ a ∈ r, a < 4)
    (h : ∀ q ∈ A.zip cs, lin n q.2 B = q.1) : spanV n A ≤ spanV n B := by
  unfold spanV
  rw [Submodule.span_le]
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨l, hl, hrl⟩ := exists_of_zip_all hcl.symm h r hr
  have hrl' : lin n l B = r := hrl
  rw [← hrl']
  exact lin_mem_spanV n l B (hc l hl) hB

theorem PCert.ok_spec {c : PCert} {P : Placement} {dd : Data} (h : c.ok P dd = true) :
    (∀ r ∈ P.rows, r.length = sumN dd.dims) ∧ c.order.Perm (List.range (sumN dd.dims)) ∧
    c.order.head? = some 0 ∧
    ((∀ r ∈ P.rows, ∀ a ∈ r, a < 4) →
      spanV (sumN dd.dims) dd.rows = spanV (sumN dd.dims) (P.rows.map (permute c.order))) := by
  unfold PCert.ok at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, hol⟩, hcont⟩, hhead⟩, h4⟩, hfl⟩, hfwd⟩, hbl⟩, hbwd⟩ := h
  refine ⟨hlen, ?_, hhead, ?_⟩
  · have hsub : List.range (sumN dd.dims) ⊆ c.order := by
      intro a ha
      have := hcont a ha
      simpa using this
    have hsp := (List.nodup_range).subperm hsub
    exact (hsp.perm_of_length_le (by rw [hol, List.length_range])).symm
  · intro hP4
    have hQ4 : ∀ r ∈ P.rows.map (permute c.order), ∀ a ∈ r, a < 4 := by
      intro r hr
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      exact permute_lt _ _ (hP4 r₀ hr₀)
    have hfwd4 : ∀ l ∈ c.fwd, ∀ a ∈ l, a < 4 := fun l hl => by
      have := h4 l (List.mem_append_left _ hl)
      simpa using this
    have hbwd4 : ∀ l ∈ c.bwd, ∀ a ∈ l, a < 4 := fun l hl => by
      have := h4 l (List.mem_append_right _ hl)
      simpa using this
    have hD4 : ∀ r ∈ dd.rows, ∀ a ∈ r, a < 4 := by
      intro r hr
      obtain ⟨l, hl, hrl⟩ := exists_of_zip_all hfl.symm hfwd r hr
      have hrl' : lin (sumN dd.dims) l (P.rows.map (permute c.order)) = r := hrl
      rw [← hrl']
      exact lin_lt _ l _ (hfwd4 l hl) hQ4
    exact le_antisymm (spanV_le_of_lin hfl hfwd4 hQ4 hfwd)
      (spanV_le_of_lin hbl hbwd4 hD4 hbwd)

/-! #### Nodes -/

theorem ok_of_treeOK {N : ℕ} {designs : List (Data × Part)} {es : List DEntry}
    {nodes : List TNode} (h : treeOK N designs es nodes = true) {i : ℕ} {tn : TNode}
    (hi : nodes[i]? = some tn) : tn.ok N designs es nodes i = true := by
  unfold treeOK at h
  exact List.all_eq_true.mp h (tn, i) (List.mem_zipIdx_iff_getElem?.mpr hi)

theorem exists_ne_zero_of_getD {l : List ℕ} {k : ℕ} (h : l.getD k 0 ≠ 0) : ∃ a ∈ l, a ≠ 0 := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hk : l[k]? with
  | none => rw [hk] at h; exact absurd rfl h
  | some a => rw [hk] at h; exact ⟨a, List.mem_of_getElem? hk, h⟩

theorem headD_ne_of_head {l : List ℕ} (h : l.head? = some 1) : l.headD 0 ≠ 0 := by
  cases l with
  | nil => simp at h
  | cons a l => simp at h; simp [h]

theorem root_ne_of_head {F : BlockFamily D} {root : ι} {dd : Data} {others : List Mark}
    (R : NodeReal F root dd others) (hdh : dd.dims.head? = some 1) {x : ι → Letter}
    (h : (gwOf R.emb dd.dims others R.bs x).headD 0 ≠ 0) : x root ≠ 0 := by
  rw [gwOf_head R.emb dd.dims rfl hdh R.h0 others R.bs x, R.hroot] at h
  intro hx
  rw [if_neg (not_not.mpr hx)] at h
  exact h rfl

/-- In a free branch the standing exclusions exclude no word. -/
theorem standing_vacuous {F : BlockFamily D} {root : ι} {dd : Data} {others : List Mark}
    (R : NodeReal F root dd others) (hdh : dd.dims.head? = some 1)
    (hfree : FreeHyp D root R.bs) {ex : Excl} (hst : standingOK dd.dims others ex = true)
    {x : ι → Letter} (hx : x ∈ D) (ht : ex.test (gwOf R.emb dd.dims others R.bs x) = true) :
    False := by
  have hsum := gwOf_sum R.emb dd.dims rfl others R.bs R.htypes R.hdisj R.hdisj' x
  have hmarks := gwOf_marks R.emb dd.dims rfl others R.bs x
  suffices h : weight x = 6 ∧ x root ≠ 0 ∧ ∃ a ∈ (markSites others R.bs).map (fun S => wtOn S x),
      a ≠ 0 by
    obtain ⟨hw, hr, a, ha, ha0⟩ := h
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hb, i, hi, hxi⟩ := exists_of_mark hS R.htypes ha0
    exact hxi (hfree x hx hw hr b hb i hi)
  cases ex with
  | exact w =>
    simp only [standingOK, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne,
      ne_eq] at hst
    obtain ⟨⟨⟨-, hh⟩, hs⟩, a, ha, ha0⟩ := hst
    simp only [Excl.test, beq_iff_eq] at ht
    refine ⟨by rw [← hsum, ht, hs], root_ne_of_head R hdh ?_, ?_⟩
    · rw [ht]
      cases w with
      | nil => simp at hh
      | cons b w => simp at hh; simp [hh]
    · rw [← hmarks, ht]
      exact ⟨a, ha, ha0⟩
  | avoid =>
    simp only [standingOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hst
    obtain ⟨hd2, hne⟩ := hst
    simp only [Excl.test, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ht
    obtain ⟨⟨h0, h6⟩, h2⟩ := ht
    refine ⟨by rw [← hsum, ← sumN_eq_sum, h6], root_ne_of_head R hdh h0, ?_⟩
    apply exists_ne_zero_of_getD (k := 0)
    rw [← hmarks, hd2]
    have hpos : 0 < others.length := List.length_pos_iff.mpr hne
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hpos, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD]
    exact h2
  | no6 => simp [standingOK] at hst
  | free6 => simp [standingOK] at hst
  | unpaired => simp [standingOK] at hst

/-- With no word of a split type, the split exclusions exclude no word. -/
theorem splitExcl_vacuous {F : BlockFamily D} {root : ι} {dd : Data} {others : List Mark}
    (R : NodeReal F root dd others) (hdh : dd.dims.head? = some 1) {taus : List (List ℕ)}
    (hnone : ∀ w ∈ taus, ∀ x ∈ D, gwOf R.emb dd.dims others R.bs x ≠ w)
    {ex : Excl × Bool} (hsp : splitExclOK dd others taus ex = true) {x : ι → Letter} (hx : x ∈ D)
    (ht : ex.1.test (gwOf R.emb dd.dims others R.bs x) = true) : False := by
  obtain ⟨e, b⟩ := ex
  simp only [splitExclOK, Bool.and_eq_true] at hsp
  obtain ⟨h1, -⟩ := hsp
  cases e with
  | exact w =>
    simp only [Excl.test, beq_iff_eq] at ht
    exact hnone w (by simpa using h1) x hx ht
  | unpaired =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
    obtain ⟨⟨hdims, rfl⟩, h114⟩ := h1
    apply hnone [1, 1, 4] (by simpa using h114) x hx
    simp only [Excl.test, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ht
    obtain ⟨⟨h0, h6⟩, h1'⟩ := ht
    have hlen : (gwOf R.emb dd.dims [] R.bs x).length = 3 := by
      rw [length_gwOf R.emb dd.dims rfl, hdims]
      rfl
    have hhead := gwOf_head R.emb dd.dims rfl hdh R.h0 [] R.bs x
    generalize gwOf R.emb dd.dims [] R.bs x = g at *
    match g, hlen with
    | [a, b, c], _ =>
      simp only [List.headD_cons] at h0 hhead
      simp only [List.getD_cons_succ, List.getD_cons_zero] at h1'
      simp only [sumN] at h6
      have ha : a = 1 := by split_ifs at hhead <;> omega
      subst ha
      subst h1'
      have hc : c = 4 := by omega
      subst hc
      rfl
  | no6 => simp at h1
  | free6 => simp at h1
  | avoid => simp at h1

/-! #### The child of a placement -/

/-- **The child step.** A weight-six word `z` of `D` through the root of a realized node has a
placement among `placements`, and the child named by any certificate of it is realized, with
some of the node's blocks. -/
theorem child_step (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    (hroot : ∀ b ∈ F.blocks, root ∉ bsites b) {dd : Data} {others : List Mark}
    (R : NodeReal F root dd others)
    (hrows : ∀ r ∈ dd.rows, r.length = sumN dd.dims ∧ ∀ a ∈ r, a < 4)
    (hnf : nfMarks others = true)
    {z : ι → Letter} (hz : z ∈ D) (hw : weight z = 6) (hr : z root ≠ 0) :
    ∃ P ∈ placements (Fintype.card ι) dd.dims dd.rows others (gwOf R.emb dd.dims others R.bs z),
      ∀ (c : PCert) (dd' : Data), c.ok P dd' = true →
        ∃ R' : NodeReal F root dd' P.left, ∀ b ∈ R'.bs, b ∈ R.bs := by
  classical
  -- scale `z` to `emb.scale 0` at the root
  have hs0 : R.emb.scale ⟨0, R.h0⟩ ≠ 0 := R.emb.scale_ne _
  have hc : R.emb.scale ⟨0, R.h0⟩ * (z root)⁻¹ ≠ 0 := mul_ne_zero hs0 (inv_ne_zero hr)
  rw [← gwOf_smul R.emb dd.dims others R.bs hc z]
  set z₁ := (R.emb.scale ⟨0, R.h0⟩ * (z root)⁻¹) • z with hz₁def
  have hz₁ : z₁ ∈ D := D.smul_mem _ hz
  have hw₁ : weight z₁ = 6 := by rw [hz₁def, weight_smul hc]; exact hw
  have hr₁ : z₁ (R.emb.site ⟨0, R.h0⟩) = R.emb.scale ⟨0, R.h0⟩ := by
    rw [R.hroot, hz₁def, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  have hr₁' : z₁ root ≠ 0 := by rw [← R.hroot, hr₁]; exact hs0
  -- the meeting data
  have hblk := isBlocks_of_nfMarks hnf
  obtain ⟨md⟩ := exists_meetData hD hred F root hroot R (nfMarks_spec hnf) hz₁ hw₁ hr₁'
  set tau := gwOf R.emb dd.dims others R.bs z₁ with htau
  set meets := md.parts.map fun q => q.1.map (·.2) with hmeets
  have hfresh : tau.getLastD 0 = (freshSites R z₁).length := by
    rw [htau, gwOf_last R.emb dd.dims rfl, length_freshSites]
  have hused : usedBlocks others meets = (metList md).map fun x => (x.1.1, x.2) :=
    usedBlocks_eq others md.parts md.hparts hblk
  set T := (sitePairs md).length with hTdef
  have hlenT : sumN dd.dims + ((metList md).map (·.1.1.size)).sum + (freshSites R z₁).length = T :=
    (length_sitePairs md).symm
  set zrow := codesOf R z₁ ++ (metList md).flatMap (fun x => rep x.1.1 x.2) ++
    List.replicate (freshSites R z₁).length 1 with hzrow
  set P := placeOf dd.dims dd.rows others (codesOf R z₁) meets (tau.getLastD 0) with hPdef
  have hrowsP : P.rows = dd.rows.map (padRow T 0) ++
      (((metList md).map fun x => (x.1.1, x.2)).zip
        (((metList md).map (·.1.1.size)).scanl (· + ·) (sumN dd.dims))).flatMap
          (fun q => (blockRows q.1.1).map (padRow T q.2)) ++ [zrow] := by
    have hT : sumN dd.dims + ((usedBlocks others meets).map (·.1.size)).sum + tau.getLastD 0 = T := by
      rw [hused, hfresh, ← hlenT, List.map_map]
      rfl
    rw [hPdef, placeOf_rows, hT, hused, hfresh, List.map_map, List.flatMap_map]
    rfl
  -- the rows of `P`
  have hdesign : ∀ r₀ ∈ dd.rows, (padRow T 0 r₀).length = T ∧ (∀ a ∈ padRow T 0 r₀, a < 4) ∧
      (embOf md).toLin (vec T (padRow T 0 r₀)) = R.emb.toLin (vec _ r₀) := by
    intro r₀ hr₀
    obtain ⟨hl, h4⟩ := hrows r₀ hr₀
    refine ⟨?_, ?_, ?_⟩
    · simp only [padRow, List.length_append, List.length_replicate]
      omega
    · intro a ha
      simp only [padRow, List.mem_append, List.mem_replicate] at ha
      rcases ha with (⟨-, rfl⟩ | ha) | ⟨-, rfl⟩
      · norm_num
      · exact h4 a ha
      · norm_num
    · exact embOf_design md r₀ hl 0 _ rfl (by omega)
  have hblock : ∀ M₁ x M₂, metList md = M₁ ++ x :: M₂ → ∀ r₀ ∈ blockRows x.1.1,
      (padRow T (sumN dd.dims + (M₁.map (·.1.1.size)).sum) r₀).length = T ∧
      (∀ a ∈ padRow T (sumN dd.dims + (M₁.map (·.1.1.size)).sum) r₀, a < 4) ∧
      (embOf md).toLin (vec T (padRow T (sumN dd.dims + (M₁.map (·.1.1.size)).sum) r₀)) =
        x.1.2.toLin (vec _ r₀) := by
    intro M₁ x M₂ hM r₀ hr₀
    obtain ⟨hl, h4⟩ := blockRows_facts x.1.1 r₀ hr₀
    have hsum := hlenT
    rw [hM, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsum
    refine ⟨?_, ?_, ?_⟩
    · simp only [padRow, List.length_append, List.length_replicate]
      omega
    · intro a ha
      simp only [padRow, List.mem_append, List.mem_replicate] at ha
      rcases ha with (⟨-, rfl⟩ | ha) | ⟨-, rfl⟩
      · norm_num
      · exact h4 a ha
      · norm_num
    · exact embOf_block md M₁ M₂ x hM r₀ hl _ _ rfl (by omega)
  have hzrowf : zrow.length = T ∧ (∀ a ∈ zrow, a < 4) ∧ (embOf md).toLin (vec T zrow) = z₁ := by
    refine ⟨?_, ?_, embOf_word md⟩
    · rw [hzrow, List.length_append, List.length_append, codesOf_length, List.length_flatMap,
        List.length_replicate, ← hlenT]
      rw [List.map_congr_left (rep_length_of md)]
    · intro a ha
      rw [hzrow, List.mem_append, List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact codesOf_lt a ha
      · obtain ⟨x, hx, hax⟩ := List.mem_flatMap.mp ha
        exact (rep_facts _ _ (metList_hits md x hx)).2.1 a hax
      · rw [List.eq_of_mem_replicate ha]
        norm_num
  have hblockmem : ∀ M₁ x M₂, metList md = M₁ ++ x :: M₂ → ∀ r₀ ∈ blockRows x.1.1,
      padRow T (sumN dd.dims + (M₁.map (·.1.1.size)).sum) r₀ ∈ P.rows := by
    intro M₁ x M₂ hM r₀ hr₀
    rw [hrowsP]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,
      (mem_zip_scanl (fun x => (x.1.1, x.2)) (·.1.1.size) (metList md) _ _).mpr
        ⟨M₁, x, M₂, hM, rfl⟩, List.mem_map_of_mem hr₀⟩))
  have hdesmem : ∀ r₀ ∈ dd.rows, padRow T 0 r₀ ∈ P.rows := by
    intro r₀ hr₀
    rw [hrowsP]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hr₀))
  have hzmem : zrow ∈ P.rows := by
    rw [hrowsP]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hrowf : ∀ r ∈ P.rows, r.length = T ∧ (∀ a ∈ r, a < 4) ∧ (embOf md).toLin (vec T r) ∈ D := by
    intro r hr
    rw [hrowsP] at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
        obtain ⟨h1, h2, h3⟩ := hdesign r₀ hr₀
        refine ⟨h1, h2, ?_⟩
        rw [h3]
        apply R.hle
        rw [DesignProof.code_eq_spanV]
        exact toLin_mem_image_spanV R.emb hr₀
      · obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.mp hr
        obtain ⟨M₁, x, M₂, hM, rfl⟩ :=
          (mem_zip_scanl (fun x => (x.1.1, x.2)) (·.1.1.size) (metList md) _ _).mp hq
        obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hrq
        obtain ⟨h1, h2, h3⟩ := hblock M₁ x M₂ hM r₀ hr₀
        refine ⟨h1, h2, ?_⟩
        rw [h3]
        obtain ⟨b, hb, -, hcode⟩ := metList_sites md (x := x) (by rw [hM]; simp)
        apply F.le b (R.hbs b hb)
        rw [← hcode]
        show _ ∈ x.1.2.image x.1.1.code
        rw [← spanV_blockRows]
        exact toLin_mem_image_spanV _ hr₀
    · rw [List.mem_singleton] at hr
      subst hr
      exact ⟨hzrowf.1, hzrowf.2.1, by rw [hzrowf.2.2]; exact hz₁⟩
  -- `P` is a placement
  have hgetLast : P.rows.getLastD [] = zrow := by
    rw [hrowsP, List.getLastD_eq_getLast?, List.getLast?_concat]
    rfl
  have hleft : P.left = leftMarks others (md.parts.map fun q => q.1.length) := by
    rw [hPdef, placeOf_left, hmeets, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    simp
  have hP : P ∈ placements (Fintype.card ι) dd.dims dd.rows others tau := by
    refine mem_placements ?_ (codesOf_head hr₁) ?_ ?_ ?_
    · rw [htau, gwOf_take R.emb dd.dims rfl]
      have h1 := mem_groupWords dd.dims (codesOf R z₁) codesOf_length codesOf_lt
      rwa [groupWts_eq_FP dd.dims 0 (codesOf R z₁) _ codesOf_length ?_] at h1
      intro j hj
      rw [codesOf_length] at hj
      rw [zero_add]
      exact (mem_suppF (⟨j, hj⟩ : Fin (sumN dd.dims))).trans (codesOf_ne _).symm
    · rw [htau, gwOf_marks R.emb dd.dims rfl, ← md.hwts]
      exact mem_meetChoices others md.parts md.hparts hblk
    · rw [hgetLast, hzrowf.1, hleft, (leftMarks_spec others md.parts md.hparts hblk).2]
      exact card_le md
    · intro r hr
      rw [hgetLast]
      have hr' : r ∈ P.rows := List.mem_of_mem_dropLast hr
      obtain ⟨h1, h2, h3⟩ := hrowf r hr'
      refine inner4_eq_zero T r zrow h1 hzrowf.1 h2 hzrowf.2.1 ?_
      rw [← Embed.inner_toLin_toLin (embOf md)]
      exact hD.iso _ h3 _ (by rw [hzrowf.2.2]; exact hz₁)
  refine ⟨P, hP, fun c dd' hok => ?_⟩
  obtain ⟨hlen, horder, h0, hspan⟩ := PCert.ok_spec hok
  have hT' : sumN dd'.dims = T := by rw [← hlen zrow hzmem, hzrowf.1]
  have hspan' := hspan fun r hr => (hrowf r hr).2.1
  rw [hT'] at hspan' horder
  have hdes : R.emb.image dd.code ≤ (embOf md).image (spanV T P.rows) := by
    rw [DesignProof.code_eq_spanV]
    apply image_spanV_le
    intro r₀ hr₀
    rw [← (hdesign r₀ hr₀).2.2]
    exact toLin_mem_image_spanV _ (hdesmem r₀ hr₀)
  have hMb : ∀ b ∈ md.Mb, bcode b ≤ (embOf md).image (spanV T P.rows) := by
    intro b hb
    obtain ⟨x, hx, hbx⟩ := forall₂_mem_left md.hrel b hb
    rw [← hbx.2.2]
    show x.1.2.image x.1.1.code ≤ _
    rw [← spanV_blockRows]
    apply image_spanV_le
    intro r₀ hr₀
    obtain ⟨M₁, M₂, hM⟩ := List.append_of_mem hx
    rw [← (hblock M₁ x M₂ hM r₀ hr₀).2.2]
    exact toLin_mem_image_spanV _ (hblockmem M₁ x M₂ hM r₀ hr₀)
  have htypes : (leftList md).map (·.1) = P.left.flatMap Mark.blocks := by
    rw [hleft, (leftMarks_spec others md.parts md.hparts hblk).1]
    rfl
  obtain ⟨R', hR'⟩ := child_real R (embOf md) P.rows (fun r hr => (hrowf r hr).2.2) hdes md.Mb
    (leftList md) md.hperm hMb (embOf_site_zero md) (fun b hb j => embOf_disjoint md hb j)
    P.left htypes c.order horder h0 dd' hT' hspan'
  exact ⟨R', fun b hb => mem_bs_of_left md (hR' ▸ hb)⟩

end TreeProof

/-- **The case tree below a realized node bounds the code.** -/
theorem tree_sound [Fintype D] (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D)
    (root : ι) (hroot : ∀ b ∈ F.blocks, root ∉ bsites b)
    {it : ITab} (designs : List (Data × Part)) (es : List DEntry) (nodes : List TNode)
    (hit : itabOK (Fintype.card ι) it = true)
    (hchk : ∀ e ∈ es, checkSys it e.sys e.certs = true)
    (hN : ∀ e ∈ es, e.sys.N = Fintype.card ι)
    (hdes : ∀ d ∈ designs, shapeOK d.1 d.2 = true ∧ repsOK d.1 d.2 0 (4 ^ d.1.reps.length) = true)
    (htree : treeOK (Fintype.card ι) designs es nodes = true)
    (i : ℕ) (tn : TNode) (hi : nodes[i]? = some tn) (dd : Data) (p : Part)
    (hd : designs[tn.des]? = some (dd, p)) (R : NodeReal F root dd tn.others)
    (hfree : tn.free = true → FreeHyp D root R.bs) :
    ∀ sg k, k < Fintype.card ι / 2 → 0 ≤ Lcode D root (Fintype.card ι) sg k := by
  classical
  suffices key : ∀ m (i : ℕ) (tn : TNode), nodes.length - i ≤ m → nodes[i]? = some tn →
      ∀ (dd : Data) (p : Part), designs[tn.des]? = some (dd, p) →
      ∀ (others : List Mark), tn.others = others → ∀ R : NodeReal F root dd others,
      (tn.free = true → FreeHyp D root R.bs) →
      ∀ sg k, k < Fintype.card ι / 2 → 0 ≤ Lcode D root (Fintype.card ι) sg k from
    key _ i tn le_rfl hi dd p hd tn.others rfl R hfree
  intro m
  induction m with
  | zero =>
    intro i tn hm hi
    rw [List.getElem?_eq_none (by omega)] at hi
    exact absurd hi (by simp)
  | succ m ih =>
    intro i tn hm hi dd p hd others hoth R hfree
    have hok := TreeProof.ok_of_treeOK htree hi
    unfold TNode.ok at hok
    rw [hd] at hok
    cases hes : es[tn.sys]? with
    | none => rw [hes] at hok; exact absurd hok (by simp)
    | some e =>
    rw [hes] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨heok, hmin⟩, heoth⟩, hnfm⟩, hp0⟩, hdh⟩, hexcl⟩, hsplits⟩ := hok
    rw [hoth] at heoth hnfm hexcl hsplits
    have he : e ∈ es := List.mem_of_getElem? hes
    obtain ⟨hshape, hreps⟩ := hdes _ (List.mem_of_getElem? hd)
    have hrows : ∀ r ∈ dd.rows, r.length = sumN dd.dims ∧ ∀ a ∈ r, a < 4 :=
      fun r hr => (DesignProof.shapeFacts hshape).codes r (List.mem_append_left _ hr)
    by_cases hbad : ∃ s ∈ tn.splits, ∃ z ∈ D, gwOf R.emb dd.dims others R.bs z = s.1
    · obtain ⟨s, hs, z, hz, hzs⟩ := hbad
      obtain ⟨⟨⟨-, hshead⟩, hssum⟩, hPlen, hPall⟩ := hsplits s hs
      have hw : weight z = 6 := by
        rw [← TreeAux.gwOf_sum R.emb dd.dims rfl others R.bs R.htypes R.hdisj R.hdisj' z, hzs, hssum]
      have hr : z root ≠ 0 := by
        apply TreeProof.root_ne_of_head R hdh
        rw [hzs]
        exact TreeProof.headD_ne_of_head hshead
      obtain ⟨P, hP, hchild⟩ := TreeProof.child_step hD hred F root hroot R hrows hnfm hz hw hr
      rw [hzs] at hP
      obtain ⟨cert, -, hc⟩ := TreeAux.exists_of_zip_all hPlen hPall P hP
      simp only [decide_eq_true_eq] at hc
      obtain ⟨hlt, hc⟩ := hc
      cases hch : nodes[cert.child]? with
      | none => rw [hch] at hc; exact absurd hc (by simp)
      | some ch =>
        rw [hch] at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hfr, hco⟩, hdd⟩ := hc
        cases hdes' : designs[ch.des]? with
        | none => rw [hdes'] at hdd; exact absurd hdd (by simp)
        | some d =>
          rw [hdes'] at hdd
          obtain ⟨dd', p'⟩ := d
          have hok' : cert.ok P dd' = true := by simpa using hdd
          obtain ⟨R', hR'⟩ := hchild cert dd' hok'
          have hlt' : cert.child < nodes.length := (List.getElem?_eq_some_iff.mp hch).1
          exact ih cert.child ch (by omega) hch dd' p' hdes' P.left hco R'
            (fun hf x hx hwx hrx b hb => hfree (hfr.symm.trans hf) x hx hwx hrx b (hR' b hb))
    · push Not at hbad
      obtain ⟨⟨eoth, emin, eexcl⟩, esys, ecerts⟩ := e
      simp only at heoth hmin hp0 hexcl
      subst heoth
      have hp0' : esys.parts.head? = some p := by
        cases hh : esys.parts.head? with
        | none => rw [hh] at hp0; simp at hp0
        | some p₀ =>
          rw [hh] at hp0
          simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at hp0
          obtain ⟨⟨h1, h2⟩, h3⟩ := hp0
          cases p₀
          cases p
          simp_all
      have hres := marked_sound hD hred F root ⟨⟨eoth, emin, eexcl⟩, esys, ecerts⟩
        (by rw [hN _ he]; exact hit) (hchk _ he) (hN _ he) heok hmin dd p hp0' hshape hreps R ?_
      · rw [hN _ he] at hres
        exact hres
      · intro ex hex x hx htest
        exfalso
        rcases hexcl ex hex with ⟨hf, hst⟩ | hsp
        · exact TreeProof.standing_vacuous R hdh (hfree hf) hst hx htest
        · refine TreeProof.splitExcl_vacuous R hdh (taus := tn.splits.map (·.1)) ?_ hsp hx htest
          intro w hw x hx
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
          exact hbad s hs x hx

/-- **A root in no tetrad.** The top's systems and the tree bound every code whose
blocks, all away from the root, have the top's types. -/
theorem singleton_sound [Fintype D] (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D)
    (root : ι) (hroot : ∀ b ∈ F.blocks, root ∉ bsites b)
    {it : ITab} (designs : List (Data × Part)) (es₀ : List Entry) (es : List DEntry)
    (nodes : List TNode) (top : TTop)
    (hit : itabOK (Fintype.card ι) it = true)
    (hchk₀ : ∀ e ∈ es₀, checkSys it e.sys e.certs = true)
    (hN₀ : ∀ e ∈ es₀, e.sys.N = Fintype.card ι)
    (hchk : ∀ e ∈ es, checkSys it e.sys e.certs = true)
    (hN : ∀ e ∈ es, e.sys.N = Fintype.card ι)
    (hdes : ∀ d ∈ designs, shapeOK d.1 d.2 = true ∧ repsOK d.1 d.2 0 (4 ^ d.1.reps.length) = true)
    (htree : treeOK (Fintype.card ι) designs es nodes = true)
    (htop : top.ok (Fintype.card ι) designs es₀ nodes = true)
    (hlay : (F.blocks.map (·.1)).Perm (top.others.flatMap Mark.blocks)) :
    ∀ sg k, k < Fintype.card ι / 2 → 0 ≤ Lcode D root (Fintype.card ι) sg k := by
  classical
  unfold TTop.ok at htop
  simp only [Bool.and_eq_true] at htop
  obtain ⟨⟨hsys, hnf⟩, hall⟩ := htop
  have hblk := TreeProof.isBlocks_of_nfMarks hnf
  -- the blocks in the order of the marks
  obtain ⟨bs, C, hbsmap, hbsC⟩ :=
    LayoutAux.exists_pick (·.1) (top.others.flatMap Mark.blocks) F.blocks hlay.symm.subperm
  have hC : C = [] := by
    have h1 := hbsC.length_eq
    have h2 := congrArg List.length hbsmap
    rw [List.length_append] at h1
    rw [List.length_map, ← hlay.length_eq, List.length_map] at h2
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hC
  rw [List.append_nil] at hbsC
  by_cases hsix : ∃ z ∈ D, weight z = 6 ∧ z root ≠ 0
  · -- a weight-six word through the root, meeting a block if one does: the tree
    obtain ⟨z, hz, hw, hr, hzfree⟩ : ∃ z ∈ D, weight z = 6 ∧ z root ≠ 0 ∧
        ((∀ b ∈ F.blocks, ∀ i ∈ bsites b, z i = 0) → FreeHyp D root F.blocks) := by
      by_cases hmeet : ∃ z ∈ D, weight z = 6 ∧ z root ≠ 0 ∧ ∃ b ∈ F.blocks, ∃ i ∈ bsites b, z i ≠ 0
      · obtain ⟨z, hz, hw, hr, b, hb, i, hi, hzi⟩ := hmeet
        exact ⟨z, hz, hw, hr, fun h => absurd (h b hb i hi) hzi⟩
      · obtain ⟨z, hz, hw, hr⟩ := hsix
        refine ⟨z, hz, hw, hr, fun _ x hx hwx hrx b hb i hi => ?_⟩
        by_contra hxi
        exact hmeet ⟨x, hx, hwx, hrx, b, hb, i, hi, hxi⟩
    obtain ⟨R0, hR0⟩ := TreeAux.topReal F root hroot top.others bs hbsC hbsmap
    obtain ⟨P, hP, hchild⟩ := TreeProof.child_step hD hred F root hroot R0
      (by simp [TreeAux.topData]) hnf hz hw hr
    set tau := gwOf R0.emb TreeAux.topData.dims top.others R0.bs z with htau
    have hlen := TreeAux.length_gwOf R0.emb TreeAux.topData.dims rfl top.others R0.bs z
    have hsum := TreeAux.gwOf_sum R0.emb TreeAux.topData.dims rfl top.others R0.bs R0.htypes
      R0.hdisj R0.hdisj' z
    have hhead := TreeAux.gwOf_head R0.emb TreeAux.topData.dims rfl rfl R0.h0 top.others R0.bs z
    rw [← htau] at hlen hsum hhead
    rw [R0.hroot, if_pos hr] at hhead
    obtain ⟨a, l, hal⟩ : ∃ a l, tau = a :: l := List.exists_cons_of_ne_nil (by
      intro h
      rw [h] at hlen
      simp at hlen)
    rw [hal, List.headD_cons] at hhead
    subst hhead
    have htau_mem : tau ∈ rootTypes top.others := by
      rw [hal, rootTypes]
      refine List.mem_map_of_mem ?_
      have hll : l.length = top.others.length + 1 := by
        rw [hal] at hlen
        simp [TreeAux.topData] at hlen
        omega
      have hls : l.sum = 5 := by
        rw [hal, List.sum_cons] at hsum
        omega
      rw [← hll, ← hls]
      exact TreeProof.mem_compositions l
    obtain ⟨s, -, hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall tau htau_mem)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
    obtain ⟨-, hPlen, hPall⟩ := hs
    obtain ⟨cert, -, hc⟩ := TreeAux.exists_of_zip_all hPlen hPall P hP
    cases hch : nodes[cert.child]? with
    | none => rw [hch] at hc; exact absurd hc (by simp)
    | some ch =>
      rw [hch] at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hfr, hco⟩, hdd⟩ := hc
      cases hdes' : designs[ch.des]? with
      | none => rw [hdes'] at hdd; exact absurd hdd (by simp)
      | some d =>
        rw [hdes'] at hdd
        obtain ⟨dd', p'⟩ := d
        have hok' : cert.ok P dd' = true := by simpa using hdd
        obtain ⟨R', hR'⟩ := hchild cert dd' hok'
        obtain ⟨cdes, cothers, cfree, csys, csplits⟩ := ch
        simp only at hco hfr hdes'
        subst hco
        refine tree_sound hD hred F root hroot designs es nodes hit hchk hN hdes htree cert.child _
          hch dd' p' hdes' R' ?_
        intro hf x hx hwx hrx b hb i hi
        rw [hfr] at hf
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hf
        obtain ⟨-, hzero⟩ := hf
        have hmarks : (tau.drop 1).dropLast =
            (markSites top.others R0.bs).map (fun S => wtOn S z) := by
          have h1 : ∀ S, (DesignAux.FP TreeAux.topData.dims 0 S).length = 1 :=
            fun S => TreeAux.length_FP _ _ _
          rw [htau, TreeAux.gwOf_eq R0.emb TreeAux.topData.dims rfl, List.append_assoc,
            List.drop_left' (h1 _), List.dropLast_concat]
        rw [hmarks] at hzero
        have hz0 := TreeAux.zero_of_marks top.others R0.bs R0.htypes R0.hdisj hzero
        rw [hR0] at hz0
        exact hzfree (fun b' hb' i' hi' => hz0 b' (hbsC.mem_iff.mpr hb') i' hi') x hx hwx hrx b
          (hbsC.mem_iff.mp (hR0 ▸ hR' b hb)) i hi
  · -- no weight-six word through the root: the systems `noSix`
    have hno : ∀ x ∈ D, weight x = 6 → x root = 0 := fun x hx hw => by
      by_contra h
      exact hsix ⟨x, hx, hw, h⟩
    have hsysE : ∀ (i : ℕ) (marks : List Mark) (ex : List (Excl × Bool)),
        (es₀[i]?.any fun e => e.ok && e.info.marks == marks && e.info.minimum == 6 &&
          e.info.cap.isNone && e.info.excl == ex) = true →
        ∃ e ∈ es₀, e.ok = true ∧ e.info.marks = marks ∧ e.info.minimum = 6 ∧
          e.info.cap = none ∧ e.info.excl = ex := by
      intro i marks ex h
      cases he : es₀[i]? with
      | none => rw [he] at h; simp at h
      | some e =>
        rw [he] at h
        simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
        exact ⟨e, List.mem_of_getElem? he, h1, h2, h3, h4, h5⟩
    split at hsys
    · obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := hsysE _ _ _ hsys
      exact TreeAux.noSix_sound hD hred F root hroot e hit (hchk₀ e he) (hN₀ e he) h1 top.others
        hblk bs hbsC hbsmap h2 h3 h4 (Or.inl h5) hno
    · simp only [Bool.and_eq_true] at hsys
      obtain ⟨hi, hj⟩ := hsys
      by_cases hf : TreeAux.FreeSix D F root
      · obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := hsysE _ _ _ hj
        exact TreeAux.noSix_w6_sound hD hred F root hroot e hit (hchk₀ e he) (hN₀ e he) h1
          top.others hblk bs hbsC hbsmap (by rw [h2]; rfl) h3 h4 h5 hf hno
      · obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := hsysE _ _ _ hi
        exact TreeAux.noSix_sound hD hred F root hroot e hit (hchk₀ e he) (hN₀ e he) h1 top.others
          hblk bs hbsC hbsmap h2 h3 h4 (Or.inr ⟨h5, hf⟩) hno
    · exact absurd hsys (by simp)

end Bound27
