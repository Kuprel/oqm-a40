import Bound27.Decomp

/-!
# Which columns may be dropped

A system keeps only some columns (coset types). Lean recomputes the
filter of `split_bounds.System` from the part data and shows that the
dropped columns are empty for every code satisfying the case hypotheses:

* the least weight of a column is odd: impossible, all words are even;
* the least weight is positive and below the minimum `m`: the case says the
  only such words lie in the marked subcode, whose own coset has least
  weight zero;
* `m = 4`, the least weight is four and some marked part has a nonzero coset:
  the case says a weight-four word meeting a marked part lies in the marked
  subcode.

The cap: the zero column gets `3 cap` and each column with zero cosets on
the marked parts and weight four on the unmarked sites gets `-1`, so the cap
row is nonnegative when the unmarked weight-four words number at most `3 cap`.
-/

namespace Bound27
open Theory.HermitianCode Check

/-- The least weight of a word of type `t` of part `p`. -/
def least (p : Part) (t : ℕ) : ℕ :=
  (((p.keys.zip p.counts).filterMap fun x =>
    if x.2.getD t 0 = 0 then none else some (sumN x.1)).min?).getD 0

/-- Type `t` of part `p` contains a word vanishing on the part, i.e. is the zero coset. -/
def isZeroType (p : Part) (t : ℕ) : Bool := partCnt p (List.replicate p.dims.length 0) t != 0

/-- Every column with its types, part by part, in grid order (`t₀ + S₀ (t₁ + S₁ (…))`). -/
def colTypes : List Part → List (ℕ × List ℕ)
  | [] => [(0, [])]
  | p :: ps => (colTypes ps).flatMap fun x =>
      (List.range (ntypes p)).map fun t => (t + ntypes p * x.1, t :: x.2)

/-- Type `t` of part `p` has a word whose local weights satisfy `P`. -/
def hasKey (p : Part) (t : ℕ) (P : List ℕ → Bool) : Bool :=
  (p.keys.zip p.counts).any fun x => x.2.getD t 0 != 0 && P x.1

/-- The excluded kinds of words, by their weights on the groups (root first,
unmarked sites last). -/
inductive Excl
  | no6
  | free6
  | exact (w : List ℕ)
  | unpaired
  | avoid
  deriving DecidableEq, Repr

def Excl.test : Excl → List ℕ → Bool
  | .no6, a => a.headD 0 != 0 && sumN a == 6
  | .free6, a => sumN a == 6 && a.getLast? == some 6
  | .exact w, a => a == w
  | .unpaired, a => a.headD 0 != 0 && sumN a == 6 && a.getD 1 0 == 1
  | .avoid, a => a.headD 0 != 0 && sumN a == 6 && a.getD 2 0 != 0

/-- The condition of a rooted weight-six kind on the local weights `k` of a part
whose first group is flat group `off`. -/
def rootedPred (e : Excl) (off : ℕ) (k : List ℕ) : Bool :=
  (off != 0 || k.headD 0 != 0) &&
    match e with
    | .unpaired => !(off ≤ 1 && 1 < off + k.length) || k.getD (1 - off) 0 == 1
    | .avoid => !(off ≤ 2 && 2 < off + k.length) || k.getD (2 - off) 0 != 0
    | _ => true

/-- Totals at most six of one word per part; the first part's word meets the root. -/
def reach6 : List (List ℕ) → List ℕ
  | [] => [0]
  | S :: Ss => ((S.flatMap fun a => (reach6 Ss).map (a + ·)).filter (· ≤ 6)).eraseDups

/-- Totals of the local words of type `t` satisfying `P`. -/
def sums6 (p : Part) (t : ℕ) (P : List ℕ → Bool) : List ℕ :=
  ((p.keys.zip p.counts).filter fun x => x.2.getD t 0 != 0 && P x.1).map fun x => sumN x.1

/-- The flat index of each part's first group. -/
def offsets : List Part → ℕ → List ℕ
  | [], _ => []
  | p :: ps, o => o :: offsets ps (o + p.dims.length)

def hasExact : List Part → List ℕ → List ℕ → Bool
  | [], [], w => w.isEmpty
  | p :: ps, t :: ts, w => hasKey p t (· == w.take p.dims.length) &&
      hasExact ps ts (w.drop p.dims.length)
  | _, _, _ => false

/-- The column with types `ts` contains a word of kind `e`. -/
def colHas (e : Excl) (parts : List Part) (ts : List ℕ) : Bool :=
  match e with
  | .free6 => ((parts.zip ts).dropLast.all fun x => isZeroType x.1 x.2) &&
      ((parts.zip ts).getLast?.any fun x =>
        hasKey x.1 x.2 fun k => sumN k == 6 && k.getLast? == some 6)
  | .exact w => hasExact parts ts w
  | e => (e != .avoid || decide (2 < (parts.flatMap Part.dims).length)) &&
      6 ∈ reach6 (((parts.zip ts).zip (offsets parts 0)).map fun x =>
        sums6 x.1.1 x.1.2 (rootedPred e x.2))

/-- Every part has the zero coset: the column of the marked subcode. -/
def isUnit (parts : List Part) (ts : List ℕ) : Bool :=
  (parts.zip ts).all fun x => isZeroType x.1 x.2

/-- The filter of `split_bounds.System` with minimum `m`, then the exclusions of
`systems27.system` (`true` = spare the marked subcode's own column). -/
def keepCol (m : ℕ) (ex : List (Excl × Bool)) (parts : List Part) (ts : List ℕ) : Bool :=
  let lw := sumN ((parts.zip ts).map fun x => least x.1 x.2)
  let marked := (parts.zip ts).dropLast.any fun x => !isZeroType x.1 x.2
  lw % 2 == 0 && (lw == 0 || m ≤ lw) && !(m == 4 && lw == 4 && marked) &&
    ex.all fun e => (e.2 && isUnit parts ts) || !colHas e.1 parts ts

/-- The kept columns are exactly those of the filter. -/
def filterOK (m : ℕ) (ex : List (Excl × Bool)) (s : Sys) : Bool :=
  ((colTypes s.parts).filter fun x => keepCol m ex s.parts x.2).map Prod.fst == s.cols

/-- The marked parts have the zero coset and the last part has least weight four. -/
def isA4 (parts : List Part) (ts : List ℕ) : Bool :=
  ((parts.zip ts).dropLast.all fun x => isZeroType x.1 x.2) &&
    ((parts.zip ts).getLast?.any fun x => least x.1 x.2 == 4)

/-- The cap terms: `3 cap` on the marked subcode's column, `-1` on the columns of
unmarked tetrads (kept columns only, as in `split_bounds`). -/
def capOK (cap : ℕ) (s : Sys) : Bool :=
  s.capTerms == (colTypes s.parts).filterMap fun x =>
    if x.1 ∈ s.cols then
      if isUnit s.parts x.2 then some (x.1, 3 * (cap : ℤ))
      else if isA4 s.parts x.2 then some (x.1, -1) else none
    else none

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι} {s : Sys} {root : ι}

/-- The marked parts: all but the last, which is the unmarked sites. -/
def Marking.marked (M : Marking D s root) : List (Σ p : Part, LocalPart D p) := M.parts.dropLast

/-- A word's weights on all groups, part by part. -/
def Marking.gw (M : Marking D s root) (x : ι → Letter) : List ℕ :=
  (M.parts.map fun a => localProfile a.2.sites a.2.grp a.1.dims.length x).flatten


/-! ## Proofs -/

namespace FilterAux
open DecompAux

/-! ### Lists -/

lemma exists_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ (L : List α), (∀ a ∈ L, ∃ b, R a b) → ∃ l, List.Forall₂ R L l
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: L, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l, hl⟩ := exists_forall₂ L fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: l, List.Forall₂.cons hb hl⟩

lemma forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hRS : ∀ a ∈ l₁, ∀ b, R a b → S a b) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h1 _ ih =>
    exact List.Forall₂.cons (hRS _ List.mem_cons_self _ h1)
      (ih fun a ha b hab => hRS a (List.mem_cons_of_mem _ ha) b hab)

lemma map_eq_of_forall₂ {α β γ : Type*} {f : α → γ} {g : β → γ} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ (fun a b => g b = f a) l₁ l₂) : l₂.map g = l₁.map f := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp [h1, ih]

lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₃ : List α} {l₂ l₄ : List β}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ R l₃ l₄) :
    List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

lemma sum_map_filterMap {α β : Type*} (l : List α) (F : α → Option β) (h : β → ℤ) :
    ((l.filterMap F).map h).sum = (l.map fun x => ((F x).map h).getD 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases hF : F a <;> simp [hF, ih]

lemma sum_ite_eq_of_nodup {l : List ℕ} (hl : l.Nodup) {c : ℕ} (hc : c ∈ l) (w : ℕ → ℤ) :
    (l.map fun c' => if c' = c then w c' else 0).sum = w c := by
  classical
  rw [← List.sum_toFinset _ hl, Finset.sum_ite_eq']
  simp [hc]

lemma flatMap_range_mul {β : Type*} (h : ℕ → β) (n : ℕ) : ∀ G : ℕ,
    (List.range G).flatMap (fun c => (List.range n).map fun t => h (t + n * c)) =
      (List.range (n * G)).map h
  | 0 => by simp
  | G + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_mul h n G, Nat.mul_succ,
      List.range_add, List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    apply List.map_congr_left
    intro t _
    show h (t + n * G) = h (n * G + t)
    rw [Nat.add_comm]

lemma sumN_append (a b : List ℕ) : sumN (a ++ b) = sumN a + sumN b := by
  simp [sumN_eq_sum]

lemma sumN_replicate (n : ℕ) : sumN (List.replicate n 0) = 0 := by
  simp [sumN_eq_sum]

/-- Every choice of one value per kept pair: the DP of `reach6` is sound. -/
lemma reach6_sound : ∀ (Ss : List (List ℕ)) (r : ℕ), r ∈ reach6 Ss →
    ∃ as : List ℕ, List.Forall₂ (fun a S => a ∈ S) as Ss ∧ as.sum = r
  | [], r, h => ⟨[], List.Forall₂.nil, by simp [reach6] at h; simp [h]⟩
  | S :: Ss, r, h => by
    simp only [reach6, List.mem_eraseDups, List.mem_filter, List.mem_flatMap,
      List.mem_map] at h
    obtain ⟨⟨a, ha, r', hr', rfl⟩, -⟩ := h
    obtain ⟨as, has, hsum⟩ := reach6_sound Ss r' hr'
    exact ⟨a :: as, List.Forall₂.cons ha has, by simp [hsum]⟩

lemma mem_sums6 {p : Part} {t : ℕ} {P : List ℕ → Bool} {r : ℕ} (h : r ∈ sums6 p t P) :
    ∃ x ∈ p.keys.zip p.counts, x.2.getD t 0 ≠ 0 ∧ P x.1 = true ∧ sumN x.1 = r := by
  unfold sums6 at h
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨x, ⟨hx, h1, h2⟩, rfl⟩ := h
  exact ⟨x, hx, h1, h2, rfl⟩

/-- A flat index covered by a part with a good key has a good value. -/
lemma index_cond (j : ℕ) (C : ℕ → Prop) :
    ∀ (ks : List (List ℕ)) (ds : List Part) (o : ℕ),
    List.Forall₂ (fun k p => k.length = p.dims.length) ks ds →
    List.Forall₂ (fun k off => off ≤ j ∧ j < off + k.length → C (k.getD (j - off) 0))
      ks (offsets ds o) →
    o ≤ j → j < o + ks.flatten.length → C (ks.flatten.getD (j - o) 0)
  | [], _, _, _, _, h1, h2 => by simp at h2; omega
  | k :: ks, p :: ds, o, hl, hc, h1, h2 => by
    obtain ⟨hl1, hl2⟩ := List.forall₂_cons.mp hl
    simp only [offsets, List.forall₂_cons] at hc
    simp only [List.flatten_cons, List.length_append] at h2 ⊢
    by_cases hj : j < o + k.length
    · have := hc.1 ⟨h1, hj⟩
      rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    · have := index_cond j C ks ds (o + p.dims.length) hl2 hc.2 (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        ← List.getD_eq_getElem?_getD]
      have e : j - o - k.length = j - (o + p.dims.length) := by omega
      rw [e]
      exact this
  | k :: ks, [], _, hl, _, _, _ => by simp at hl

/-! ### Parts -/

/-- The weights of `x` on the groups of the parts of `L`, part by part. -/
def gwL (L : List (Σ p : Part, LocalPart D p)) (x : ι → Letter) : List ℕ :=
  (L.map fun a => localProfile a.2.sites a.2.grp a.1.dims.length x).flatten

omit [Fintype ι] [DecidableEq ι] in
lemma length_localProfile (sites : Finset ι) (grp : ι → ℕ) (n : ℕ) (x : ι → Letter) :
    (localProfile sites grp n x).length = n := by
  simp [localProfile]

lemma length_gwL (L : List (Σ p : Part, LocalPart D p)) (x : ι → Letter) :
    (gwL L x).length = (fd L).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [gwL, List.map_cons, List.flatten_cons, List.length_append, fd_cons] at ih ⊢
    rw [ih, length_localProfile]

lemma gwL_cons (a : Σ p : Part, LocalPart D p) (L : List (Σ p : Part, LocalPart D p))
    (x : ι → Letter) :
    gwL (a :: L) x = localProfile a.2.sites a.2.grp a.1.dims.length x ++ gwL L x := rfl

lemma gwL_append (L₁ L₂ : List (Σ p : Part, LocalPart D p)) (x : ι → Letter) :
    gwL (L₁ ++ L₂) x = gwL L₁ x ++ gwL L₂ x := by
  simp [gwL]

lemma lcond_gwL (L : List (Σ p : Part, LocalPart D p)) (x : ι → Letter) :
    lcond L x (gwL L x) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hl := length_localProfile a.2.sites a.2.grp a.1.dims.length x
    rw [gwL_cons]
    simp only [lcond]
    exact ⟨(List.take_left' hl).symm, by rw [List.drop_left' hl]; exact ih⟩

lemma gwL_of_lcond (L : List (Σ p : Part, LocalPart D p)) (x : ι → Letter) (wl : List ℕ)
    (h : lcond L x wl) : gwL L x = wl := by
  induction L generalizing wl with
  | nil => simp only [lcond] at h; subst h; rfl
  | cons a L ih =>
    simp only [lcond] at h
    rw [gwL_cons, h.1, ih _ h.2, List.take_append_drop]

/-- The weight is the sum of the weights on the groups. -/
lemma weight_eq_sumN (L : List (Σ p : Part, LocalPart D p))
    (hL : L.Pairwise fun a b => Disjoint a.2.sites b.2.sites)
    (hcov : ∀ i, ∃ a ∈ L, i ∈ a.2.sites) (x : ι → Letter) :
    weight x = sumN (gwL L x) := by
  classical
  have hlt : ∀ i, gAux L 0 i < (fd L).length := fun i => by
    simpa using gAux_lt L 0 i (hcov i)
  let g : ι → Fin (fd L).length := fun i => ⟨gAux L 0 i, hlt i⟩
  have hl := (lcond_iff L hL 0 x (gwL L x) (length_gwL L x)).mpr (lcond_gwL L x)
  have hp : ∀ k : Fin (fd L).length, profile g x k = (gwL L x).getD k 0 := by
    intro k
    rw [← hl k.val k.2]
    unfold profile group
    congr 1
    ext i
    simp [g, Fin.ext_iff]
  rw [← sum_profile g x, Finset.sum_congr rfl fun k _ => hp k, ← List.sum_ofFn,
    ofFn_getD _ (length_gwL L x), sumN_eq_sum]

lemma localCount_ne_zero {U : Submodule Letter (ι → Letter)} {sites : Finset ι}
    {grp : ι → ℕ} {n : ℕ} {x : ι → Letter} {w : List ℕ} :
    localCount U sites grp n x w ≠ 0 ↔ ∃ u ∈ U, localProfile sites grp n (x + u) = w := by
  classical
  unfold localCount
  rw [Finset.card_ne_zero]
  simp [Finset.Nonempty]

lemma partCnt_ne_zero {p : Part} {u : List ℕ} {t : ℕ} :
    partCnt p u t ≠ 0 ↔ ∃ x ∈ p.keys.zip p.counts, x.1 = u ∧ x.2.getD t 0 ≠ 0 := by
  unfold partCnt
  rw [Ne, List.sum_eq_zero_iff]
  simp only [List.mem_map, not_forall]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hne⟩
    by_cases h : x.1 = u
    · rw [if_pos h] at hne
      exact ⟨x, hx, h, hne⟩
    · rw [if_neg h] at hne
      exact absurd rfl hne
  · rintro ⟨x, hx, h, hne⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [if_pos h]; exact hne⟩

lemma length_of_partCnt {p : Part} (hp : partOK p = true) {u : List ℕ} {t : ℕ}
    (h : partCnt p u t ≠ 0) : u.length = p.dims.length := by
  obtain ⟨x, hx, rfl, -⟩ := partCnt_ne_zero.mp h
  exact (partOK_key hp (List.of_mem_zip hx).1).length_eq

lemma partCnt_typeOf (a : Σ p : Part, LocalPart D p) {v : ι → Letter} (hv : v ∈ D)
    (w : List ℕ) (hw : w.length = a.1.dims.length) :
    partCnt a.1 w (typeOf a.2 v) =
      localCount a.2.sub a.2.sites a.2.grp a.1.dims.length v w :=
  ((typeOf_spec a.2 hv).2 w hw).symm

/-- `v`'s own local profile is a key of its type. -/
lemma own_key (a : Σ p : Part, LocalPart D p) {v : ι → Letter} (hv : v ∈ D) :
    partCnt a.1 (localProfile a.2.sites a.2.grp a.1.dims.length v) (typeOf a.2 v) ≠ 0 := by
  rw [partCnt_typeOf a hv _ (length_localProfile _ _ _ _), localCount_ne_zero]
  exact ⟨0, a.2.sub.zero_mem, by rw [add_zero]⟩

/-- An element of the sum of the subcodes agrees on each part with an element of
that part's subcode. -/
lemma restrict_sub : ∀ (L : List (Σ p : Part, LocalPart D p)),
    (L.Pairwise fun a b => Disjoint a.2.sites b.2.sites) → ∀ {u : ι → Letter}, u ∈ subL L →
    ∀ {a : Σ p : Part, LocalPart D p}, a ∈ L → ∃ y ∈ a.2.sub, ∀ i ∈ a.2.sites, u i = y i
  | [], _, _, _, _, ha => by simp at ha
  | b :: L, hL, u, hu, a, ha => by
    rw [List.pairwise_cons] at hL
    rw [subL_cons, Submodule.mem_sup] at hu
    obtain ⟨y, hy, z, hz, rfl⟩ := hu
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨y, hy, fun i hi => ?_⟩
      rw [Pi.add_apply, subL_supp L hz i
        (fun c hc hic => Finset.disjoint_left.mp (hL.1 c hc) hi hic), add_zero]
    · obtain ⟨y', hy', h'⟩ := restrict_sub L hL.2 hz ha
      refine ⟨y', hy', fun i hi => ?_⟩
      rw [Pi.add_apply, b.2.supp y hy i (fun hib => Finset.disjoint_left.mp (hL.1 a ha) hib hi),
        zero_add, h' i hi]

/-- Elements of the subcodes, one per part, glue to an element of their sum. -/
lemma agree_sub : ∀ (L : List (Σ p : Part, LocalPart D p)),
    (L.Pairwise fun a b => Disjoint a.2.sites b.2.sites) → ∀ (v : ι → Letter),
    (∀ a ∈ L, ∃ y ∈ a.2.sub, ∀ i ∈ a.2.sites, v i = y i) →
    ∃ m ∈ subL L, ∀ a ∈ L, ∀ i ∈ a.2.sites, v i = m i
  | [], _, _, _ => ⟨0, Submodule.zero_mem _, by simp⟩
  | b :: L, hL, v, h => by
    rw [List.pairwise_cons] at hL
    obtain ⟨y, hy, hyv⟩ := h b List.mem_cons_self
    obtain ⟨m, hm, hmv⟩ := agree_sub L hL.2 v (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨y + m, by rw [subL_cons]; exact Submodule.add_mem_sup hy hm, fun a ha i hi => ?_⟩
    rw [Pi.add_apply]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [subL_supp L hm i (fun c hc hic => Finset.disjoint_left.mp (hL.1 c hc) hi hic),
        add_zero]
      exact hyv i hi
    · rw [b.2.supp y hy i (fun hib => Finset.disjoint_left.mp (hL.1 a ha) hib hi), zero_add]
      exact hmv a ha i hi

lemma subL_append_le (L₁ L₂ : List (Σ p : Part, LocalPart D p)) : subL L₁ ≤ subL (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact bot_le
  | cons a L ih =>
    rw [List.cons_append, subL_cons, subL_cons]
    exact sup_le_sup_left ih _

omit [Fintype ι] [DecidableEq ι] in
lemma localProfile_zero_iff (sites : Finset ι) (grp : ι → ℕ) (n : ℕ) (x : ι → Letter)
    (hg : ∀ i ∈ sites, grp i < n) :
    localProfile sites grp n x = List.replicate n 0 ↔ ∀ i ∈ sites, x i = 0 := by
  rw [localProfile_eq_iff _ _ _ _ _ List.length_replicate]
  constructor
  · intro h i hi
    have := h (grp i) (hg i hi)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hg i hi, if_true,
      Option.getD_some] at this
    unfold wtOn at this
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    by_contra hx
    exact this (Finset.mem_filter.mpr ⟨hi, rfl⟩) hx
  · intro h k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hk, if_true,
      Option.getD_some]
    unfold wtOn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hx
    exact hx (h i (Finset.mem_filter.mp hi).1)

/-- A zero type: some element of the part's subcode cancels `v` on the part. -/
lemma isZeroType_iff (a : Σ p : Part, LocalPart D p) {v : ι → Letter} (hv : v ∈ D) :
    isZeroType a.1 (typeOf a.2 v) = true ↔ ∃ y ∈ a.2.sub, ∀ i ∈ a.2.sites, v i + y i = 0 := by
  unfold isZeroType
  rw [bne_iff_ne, partCnt_typeOf a hv _ List.length_replicate, localCount_ne_zero]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  rw [localProfile_zero_iff _ _ _ _ a.2.grp_lt]
  rfl

lemma sumN_gwL_zero (L : List (Σ p : Part, LocalPart D p)) {x : ι → Letter}
    (hx : ∀ a ∈ L, ∀ i ∈ a.2.sites, x i = 0) : sumN (gwL L x) = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [gwL_cons, sumN_append, ih (fun b hb => hx b (List.mem_cons_of_mem _ hb)),
      (localProfile_zero_iff _ _ _ _ a.2.grp_lt).mpr (hx a List.mem_cons_self), sumN_replicate]

lemma length_flatten_of_forall₂ {L : List (Σ p : Part, LocalPart D p)} {ks : List (List ℕ)}
    (h : List.Forall₂ (fun a k => k.length = a.1.dims.length) L ks) :
    ks.flatten.length = (fd L).length := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp [h1, ih]

lemma partsCount_ne_zero {v : ι → Letter} {L : List (Σ p : Part, LocalPart D p)}
    {ks : List (List ℕ)}
    (h : List.Forall₂ (fun a k => k.length = a.1.dims.length ∧
      partCnt a.1 k (typeOf a.2 v) ≠ 0) L ks) :
    partsCount (L.map Sigma.fst) ks.flatten (L.map fun a => typeOf a.2 v) ≠ 0 := by
  induction h with
  | nil => simp [partsCount]
  | cons h1 _ ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [partsCount_cons_append _ _ _ _ _ _ h1.1]
    exact Nat.mul_ne_zero h1.2 ih

/-- **Realizing keys.** Keys of the types of `v`, one per part, are the local
weights of some word of `v + sub`. -/
lemma realize (L : List (Σ p : Part, LocalPart D p))
    (hL : L.Pairwise fun a b => Disjoint a.2.sites b.2.sites)
    (hok : ∀ a ∈ L, partOK a.1 = true) {v : ι → Letter} (hv : v ∈ D) {ks : List (List ℕ)}
    (hks : List.Forall₂ (fun a k => partCnt a.1 k (typeOf a.2 v) ≠ 0) L ks) :
    ∃ u ∈ subL L, gwL L (v + u) = ks.flatten := by
  classical
  have hks' : List.Forall₂ (fun a k => k.length = a.1.dims.length ∧
      partCnt a.1 k (typeOf a.2 v) ≠ 0) L ks :=
    forall₂_imp_mem hks fun a ha k (hk : partCnt a.1 k (typeOf a.2 v) ≠ 0) =>
      And.intro (length_of_partCnt (hok a ha) hk) hk
  have hlen : ks.flatten.length = (fd L).length :=
    length_flatten_of_forall₂ (hks'.imp fun _ _ h => h.1)
  have hc := count_eq L hL v hv ks.flatten hlen
  have hne := partsCount_ne_zero hks'
  rw [← hc] at hne
  obtain ⟨u, hu⟩ := Finset.card_ne_zero.mp hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact ⟨u, hu.1, gwL_of_lcond L _ _ hu.2⟩


/-! ### Least weights -/

lemma least_le {p : Part} {t : ℕ} {x : List ℕ × List ℕ} (hx : x ∈ p.keys.zip p.counts)
    (h : x.2.getD t 0 ≠ 0) : least p t ≤ sumN x.1 := by
  have hmem : sumN x.1 ∈ (p.keys.zip p.counts).filterMap fun x =>
      if x.2.getD t 0 = 0 then none else some (sumN x.1) :=
    List.mem_filterMap.mpr ⟨x, hx, by rw [if_neg h]⟩
  unfold least
  cases hm : ((p.keys.zip p.counts).filterMap fun x =>
      if x.2.getD t 0 = 0 then none else some (sumN x.1)).min? with
  | none =>
    rw [List.min?_eq_none_iff] at hm
    rw [hm] at hmem
    simp at hmem
  | some a =>
    exact (List.min?_eq_some_iff.mp hm).2 _ hmem

lemma least_mem {p : Part} {t : ℕ} (h : ∃ x ∈ p.keys.zip p.counts, x.2.getD t 0 ≠ 0) :
    ∃ x ∈ p.keys.zip p.counts, x.2.getD t 0 ≠ 0 ∧ sumN x.1 = least p t := by
  obtain ⟨x, hx, h⟩ := h
  have hmem : sumN x.1 ∈ (p.keys.zip p.counts).filterMap fun x =>
      if x.2.getD t 0 = 0 then none else some (sumN x.1) :=
    List.mem_filterMap.mpr ⟨x, hx, by rw [if_neg h]⟩
  unfold least
  cases hm : ((p.keys.zip p.counts).filterMap fun x =>
      if x.2.getD t 0 = 0 then none else some (sumN x.1)).min? with
  | none =>
    rw [List.min?_eq_none_iff] at hm
    rw [hm] at hmem
    simp at hmem
  | some a =>
    obtain ⟨y, hy, hya⟩ := List.mem_filterMap.mp (List.min?_mem hm)
    by_cases h0 : y.2.getD t 0 = 0
    · rw [if_pos h0] at hya
      cases hya
    · rw [if_neg h0] at hya
      exact ⟨y, hy, h0, Option.some.inj hya⟩

lemma least_zero {p : Part} {t : ℕ} (h : isZeroType p t = true) : least p t = 0 := by
  unfold isZeroType at h
  obtain ⟨x, hx, hx1, hx2⟩ := partCnt_ne_zero.mp (bne_iff_ne.mp h)
  have := least_le hx hx2
  rw [hx1, sumN_replicate] at this
  omega

/-- With the zero subcode, the least weight of `v`'s type is `v`'s own weight there. -/
lemma least_bot (a : Σ p : Part, LocalPart D p) (hp : partOK a.1 = true) (hbot : a.2.sub = ⊥)
    {v : ι → Letter} (hv : v ∈ D) :
    least a.1 (typeOf a.2 v) = sumN (localProfile a.2.sites a.2.grp a.1.dims.length v) := by
  obtain ⟨x, hx, -, hx2⟩ := partCnt_ne_zero.mp (own_key a hv)
  obtain ⟨y, hy, hy0, hyl⟩ := least_mem ⟨x, hx, hx2⟩
  rw [← hyl]
  have hc : partCnt a.1 y.1 (typeOf a.2 v) ≠ 0 := partCnt_ne_zero.mpr ⟨y, hy, rfl, hy0⟩
  have hl := length_of_partCnt hp hc
  rw [partCnt_typeOf a hv _ hl, localCount_ne_zero] at hc
  obtain ⟨u, hu, hlu⟩ := hc
  rw [hbot, Submodule.mem_bot] at hu
  rw [← hlu, hu, add_zero]

/-! ### Columns and the cap row -/

lemma mem_colTypes : ∀ (L : List (Σ p : Part, LocalPart D p)) {v : ι → Letter}, v ∈ D →
    (colOfAux L v, L.map fun a => typeOf a.2 v) ∈ colTypes (L.map Sigma.fst)
  | [], _, _ => by simp [colOfAux, colTypes]
  | a :: L, v, hv => by
    simp only [List.map_cons, colTypes, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, mem_colTypes L hv, typeOf a.2 v, (typeOf_spec a.2 hv).1, rfl⟩

lemma colTypes_eq : ∀ ps : List Part,
    colTypes ps = (List.range (gridSize ps)).map fun c => (c, digits ps c)
  | [] => rfl
  | p :: ps => by
    rw [colTypes, colTypes_eq ps, List.flatMap_map, gridSize,
      ← flatMap_range_mul (fun c => (c, digits (p :: ps) c)) (ntypes p) (gridSize ps)]
    apply List.flatMap_congr
    intro c _
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have hpos : 0 < ntypes p := by omega
    simp only [digits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ht, zero_add]

lemma caprow_eq {cap : ℕ} (hc : capOK cap s = true) {c : ℕ} (hcs : c ∈ s.cols)
    (hcG : c < gridSize s.parts) :
    caprow s c = if isUnit s.parts (digits s.parts c) then 3 * (cap : ℤ)
      else if isA4 s.parts (digits s.parts c) then -1 else 0 := by
  unfold capOK at hc
  have hct := beq_iff_eq.mp hc
  unfold caprow
  rw [hct, colTypes_eq, List.filterMap_map, sum_map_filterMap]
  refine Eq.trans ?_ (sum_ite_eq_of_nodup List.nodup_range (List.mem_range.mpr hcG)
    (fun c => if isUnit s.parts (digits s.parts c) then 3 * (cap : ℤ)
      else if isA4 s.parts (digits s.parts c) then -1 else 0))
  congr 1
  apply List.map_congr_left
  intro c' _
  by_cases h1 : c' = c
  · subst h1
    simp only [Function.comp, hcs, if_true]
    split_ifs <;> simp
  · by_cases h2 : c' ∈ s.cols
    · simp only [Function.comp, h1, h2, if_true, if_false]
      split_ifs <;> simp [h1]
    · simp [Function.comp, h1, h2]

open Classical in
lemma sum_cols_weight {root : ι} (M : Marking D s root) (hs : sysOK s = true)
    (hcol : ∀ v ∈ D, M.colOf v ∈ s.cols) (f : ℕ → ℤ) :
    (s.cols.map fun c => M.weight c * f c).sum =
      ∑ v ∈ Finset.univ.filter (fun v : ι → Letter => v ∈ D), f (M.colOf v) := by
  classical
  rw [← List.sum_toFinset _ (cols_nodup hs),
    ← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ.filter (fun v : ι → Letter => v ∈ D))
      (t := s.cols.toFinset) (g := M.colOf) (fun v hv => List.mem_toFinset.mpr
        (hcol v (Finset.mem_filter.mp hv).2)) f]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  unfold Marking.weight
  congr 2

/-! ### The system -/

lemma sysOK_cols_lt {s : Sys} (hs : sysOK s = true) : ∀ c ∈ s.cols, c < gridSize s.parts := by
  simp only [sysOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  exact hs.1.2

lemma sysOK_ne_nil {s : Sys} (hs : sysOK s = true) : s.parts ≠ [] := by
  simp only [sysOK, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact List.ne_nil_of_length_pos hs.1.1.1.1.1.1.2

lemma sysOK_flat {s : Sys} (hs : sysOK s = true) : 1 < (flatDims s).length := by
  simp only [sysOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hN⟩, hlen⟩, hhead⟩, hsum⟩, -⟩, -⟩, -⟩, -⟩ := hs
  have hfl : sumN (flatDims s) = s.N := by
    rw [flatDims, ← sumN_map_sumN, List.map_map]; exact hsum
  obtain ⟨p, ps, hp⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen)
  rw [hp, List.headD_cons] at hhead
  rw [flatDims, hp, List.map_cons, List.flatten_cons] at hfl ⊢
  cases hd : p.dims with
  | nil => rw [hd] at hhead; simp at hhead
  | cons d ds =>
    rw [hd] at hhead hfl
    simp only [List.headD_cons] at hhead
    simp only [List.cons_append, List.length_cons] at hfl ⊢
    rcases h : ds ++ (ps.map Part.dims).flatten with _ | ⟨x, xs⟩
    · rw [h] at hfl; simp [sumN] at hfl; omega
    · simp

lemma fd_eq_flatDims {root : ι} (M : Marking D s root) : fd M.parts = flatDims s := by
  rw [flatDims, ← M.fst, List.map_map]; rfl

lemma flatMap_dims : ∀ (L : List (Σ p : Part, LocalPart D p)),
    (L.map Sigma.fst).flatMap Part.dims = fd L
  | [] => rfl
  | a :: L => by rw [List.map_cons, List.flatMap_cons, flatMap_dims L, fd_cons]

/-! ### The excluded kinds -/

lemma keys_of_dp {v : ι → Letter} (P : ℕ → List ℕ → Bool) :
    ∀ (L : List (Σ p : Part, LocalPart D p)) (o : ℕ) (as : List ℕ),
    List.Forall₂ (fun a S => a ∈ S) as ((((L.map Sigma.fst).zip
      (L.map fun a => typeOf a.2 v)).zip (offsets (L.map Sigma.fst) o)).map fun x =>
        sums6 x.1.1 x.1.2 (P x.2)) →
    ∃ ks, List.Forall₂ (fun a k => partCnt a.1 k (typeOf a.2 v) ≠ 0) L ks ∧ ks.map sumN = as ∧
      List.Forall₂ (fun k off => P off k = true) ks (offsets (L.map Sigma.fst) o)
  | [], o, as, h => by
    simp only [List.map_nil, List.zip_nil_left, List.forall₂_nil_right_iff] at h
    subst h
    exact ⟨[], List.Forall₂.nil, rfl, List.Forall₂.nil⟩
  | a :: L, o, as, h => by
    simp only [List.map_cons, offsets, List.zip_cons_cons, List.forall₂_cons_right_iff] at h
    obtain ⟨r, as', hr, has', rfl⟩ := h
    obtain ⟨x, hx, hx0, hP, rfl⟩ := mem_sums6 hr
    obtain ⟨ks, h1, h2, h3⟩ := keys_of_dp P L _ as' has'
    exact ⟨x.1 :: ks, List.Forall₂.cons (partCnt_ne_zero.mpr ⟨x, hx, rfl, hx0⟩) h1,
      by simp [h2], List.Forall₂.cons hP h3⟩

lemma rooted_sound (L : List (Σ p : Part, LocalPart D p))
    (hL : L.Pairwise fun a b => Disjoint a.2.sites b.2.sites)
    (hok : ∀ a ∈ L, partOK a.1 = true) {v : ι → Letter} (hv : v ∈ D) (e : Excl)
    (he : e = .no6 ∨ e = .unpaired ∨ e = .avoid)
    (h1 : 1 < (fd L).length) (h2 : e = .avoid → 2 < (fd L).length)
    (h : 6 ∈ reach6 ((((L.map Sigma.fst).zip (L.map fun a => typeOf a.2 v)).zip
      (offsets (L.map Sigma.fst) 0)).map fun x => sums6 x.1.1 x.1.2 (rootedPred e x.2))) :
    ∃ u ∈ subL L, e.test (gwL L (v + u)) = true := by
  obtain ⟨as, has, hsum⟩ := reach6_sound _ _ h
  obtain ⟨ks, hk1, hk2, hk3⟩ := keys_of_dp (v := v) (rootedPred e) L 0 as has
  obtain ⟨u, hu, hgw⟩ := realize L hL hok hv hk1
  refine ⟨u, hu, ?_⟩
  rw [hgw]
  have hk1' : List.Forall₂ (fun a k => k.length = a.1.dims.length) L ks :=
    forall₂_imp_mem hk1 fun a ha k hk => length_of_partCnt (hok a ha) hk
  have hlen : List.Forall₂ (fun k p => k.length = p.dims.length) ks (L.map Sigma.fst) := by
    rw [List.forall₂_map_right_iff]
    exact hk1'.flip
  have hflen : ks.flatten.length = (fd L).length := length_flatten_of_forall₂ hk1'
  have hs6 : sumN ks.flatten = 6 := by rw [← sumN_map_sumN, hk2, sumN_eq_sum, hsum]
  have hhead : ks.flatten.headD 0 ≠ 0 := by
    cases ks with
    | nil => simp at hk2; subst hk2; simp at hsum
    | cons k ks =>
      cases L with
      | nil => cases hk1
      | cons a L =>
        simp only [List.map_cons, offsets, List.forall₂_cons] at hk3
        have := hk3.1
        simp only [rootedPred, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
          not_true_eq_false, false_or] at this
        cases k with
        | nil => simp at this
        | cons b k => simpa using this.1
  have hidx : ∀ (j : ℕ) (C : ℕ → Prop), j < (fd L).length →
      (∀ off k, rootedPred e off k = true → off ≤ j ∧ j < off + k.length →
        C (k.getD (j - off) 0)) → C (ks.flatten.getD j 0) := by
    intro j C hj hC
    have := index_cond j C ks (L.map Sigma.fst) 0 hlen (hk3.imp fun k off hk => hC off k hk)
      (Nat.zero_le _) (by omega)
    simpa using this
  rcases he with rfl | rfl | rfl
  · simp only [Excl.test, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨hhead, hs6⟩
  · have := hidx 1 (· = 1) h1 (fun off k hk hg => by
      simp [rootedPred] at hk
      rcases hk.2 with (hc | hc) | hc
      · omega
      · omega
      · simp only [List.getD_eq_getElem?_getD]; exact hc)
    simp only [Excl.test, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨hhead, hs6⟩, this⟩
  · have := hidx 2 (· ≠ 0) (h2 rfl) (fun off k hk hg => by
      simp [rootedPred] at hk
      rcases hk.2 with (hc | hc) | hc
      · omega
      · omega
      · simp only [List.getD_eq_getElem?_getD]; exact hc)
    simp only [Excl.test, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨hhead, hs6⟩, this⟩

lemma hasExact_sound {v : ι → Letter} : ∀ (L : List (Σ p : Part, LocalPart D p)) (w : List ℕ),
    hasExact (L.map Sigma.fst) (L.map fun a => typeOf a.2 v) w = true →
    ∃ ks, List.Forall₂ (fun a k => partCnt a.1 k (typeOf a.2 v) ≠ 0) L ks ∧ ks.flatten = w
  | [], w, h => ⟨[], List.Forall₂.nil, by simp [hasExact] at h; simp [h]⟩
  | a :: L, w, h => by
    simp only [List.map_cons, hasExact, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    unfold hasKey at h1
    obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hx'
    obtain ⟨ks, hks, hflat⟩ := hasExact_sound L _ h2
    refine ⟨x.1 :: ks, List.Forall₂.cons (partCnt_ne_zero.mpr ⟨x, hx, rfl, hx'.1⟩) hks, ?_⟩
    rw [List.flatten_cons, hflat, hx'.2, List.take_append_drop]

lemma free6_sound (L : List (Σ p : Part, LocalPart D p))
    (hL : L.Pairwise fun a b => Disjoint a.2.sites b.2.sites)
    (hok : ∀ a ∈ L, partOK a.1 = true) (hne : L ≠ []) {v : ι → Letter} (hv : v ∈ D)
    (h : colHas .free6 (L.map Sigma.fst) (L.map fun a => typeOf a.2 v) = true) :
    ∃ u ∈ subL L, Excl.test .free6 (gwL L (v + u)) = true := by
  obtain ⟨L', aL, rfl⟩ : ∃ L' aL, L = L' ++ [aL] := by
    rcases List.eq_nil_or_concat L with h | ⟨L', b, h⟩
    · exact absurd h hne
    · exact ⟨L', b, by rw [h, List.concat_eq_append]⟩
  simp only [colHas] at h
  rw [List.zip_map'] at h
  simp only [List.map_append, List.map_cons, List.map_nil, List.dropLast_concat,
    List.getLast?_concat, Option.any_some, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hz, hk⟩ := h
  unfold hasKey at hk
  obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hx'
  have hks : List.Forall₂ (fun a k => partCnt a.1 k (typeOf a.2 v) ≠ 0) (L' ++ [aL])
      (L'.map (fun a => List.replicate a.1.dims.length 0) ++ [x.1]) := by
    refine forall₂_append ?_
      (List.Forall₂.cons (partCnt_ne_zero.mpr ⟨x, hx, rfl, hx'.1⟩) List.Forall₂.nil)
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro a ha
    have := hz _ (List.mem_map_of_mem (f := fun a => (a.1, typeOf a.2 v)) ha)
    exact bne_iff_ne.mp this
  obtain ⟨u, hu, hgw⟩ := realize _ hL hok hv hks
  refine ⟨u, hu, ?_⟩
  rw [hgw, List.flatten_append, List.flatten_singleton]
  have h0 : sumN (L'.map fun a => List.replicate a.1.dims.length 0).flatten = 0 := by
    rw [← sumN_map_sumN, List.map_map]
    simp [sumN_eq_sum, Function.comp_def]
  simp [Excl.test, sumN_append, h0, hx'.2.1, List.getLast?_append, hx'.2.2]

/-- **Excluded kinds are sound.** If the column of `v` has a word of kind `e`, some
word of `v + sub` is of kind `e`. -/
lemma colHas_sound (L : List (Σ p : Part, LocalPart D p))
    (hL : L.Pairwise fun a b => Disjoint a.2.sites b.2.sites)
    (hok : ∀ a ∈ L, partOK a.1 = true) (hne : L ≠ []) (h1 : 1 < (fd L).length)
    {v : ι → Letter} (hv : v ∈ D) (e : Excl)
    (h : colHas e (L.map Sigma.fst) (L.map fun a => typeOf a.2 v) = true) :
    ∃ u ∈ subL L, e.test (gwL L (v + u)) = true := by
  cases e with
  | free6 => exact free6_sound L hL hok hne hv h
  | exact w =>
    obtain ⟨ks, hks, hflat⟩ := hasExact_sound L w h
    obtain ⟨u, hu, hgw⟩ := realize L hL hok hv hks
    exact ⟨u, hu, by simp [Excl.test, hgw, hflat]⟩
  | no6 =>
    simp only [colHas, Bool.and_eq_true, decide_eq_true_eq] at h
    exact rooted_sound L hL hok hv .no6 (Or.inl rfl) h1 (by simp) h.2
  | unpaired =>
    simp only [colHas, Bool.and_eq_true, decide_eq_true_eq] at h
    exact rooted_sound L hL hok hv .unpaired (Or.inr (Or.inl rfl)) h1 (by simp) h.2
  | avoid =>
    simp only [colHas, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 : 2 < (fd L).length := by
      have := h.1
      simpa [flatMap_dims] using this
    exact rooted_sound L hL hok hv .avoid (Or.inr (Or.inr rfl)) h1 (fun _ => h2) h.2

end FilterAux

open FilterAux DecompAux in
/-- **The filter is sound.** Hypotheses: words below the minimum lie in the marked
subcode; for minimum four, so do weight-four words meeting a marked part; a word
of an excluded kind lies in the marked subcode, and only for a spared (`!`) kind. -/
theorem Marking.hcol (M : Marking D s root) (hD : SelfDual D) (hs : sysOK s = true) (m : ℕ)
    (ex : List (Excl × Bool)) (hf : filterOK m ex s = true)
    (hmin : ∀ x ∈ D, x ≠ 0 → Theory.HermitianCode.weight x < m → x ∈ M.sub)
    (h4 : m = 4 → ∀ x ∈ D, Theory.HermitianCode.weight x = 4 →
      (∃ a ∈ M.marked, ∃ i ∈ a.2.sites, x i ≠ 0) → x ∈ M.sub)
    (hex : ∀ e ∈ ex, ∀ x ∈ D, e.1.test (M.gw x) = true → e.2 = true ∧ x ∈ M.sub) :
    ∀ v ∈ D, M.colOf v ∈ s.cols := by
  classical
  intro v hv
  have hok : ∀ a ∈ M.parts, partOK a.1 = true := fun a ha =>
    sysOK_partOK hs a.1 (M.fst ▸ List.mem_map_of_mem ha)
  have hne : M.parts ≠ [] := by
    intro h
    apply sysOK_ne_nil hs
    rw [← M.fst, h]
    rfl
  have h1 : 1 < (fd M.parts).length := by
    rw [fd_eq_flatDims M]
    exact sysOK_flat hs
  have hfst : s.parts = M.parts.map Sigma.fst := M.fst.symm
  have hzip : s.parts.zip (M.parts.map fun a => typeOf a.2 v) =
      M.parts.map fun a => (a.1, typeOf a.2 v) := by
    rw [hfst]
    exact List.zip_map'
  have hmem : (M.colOf v, M.parts.map fun a => typeOf a.2 v) ∈ colTypes s.parts := by
    rw [hfst]
    exact mem_colTypes M.parts hv
  suffices hk : keepCol m ex s.parts (M.parts.map fun a => typeOf a.2 v) = true by
    unfold filterOK at hf
    rw [← beq_iff_eq.mp hf]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, hk⟩, rfl⟩
  obtain ⟨lw, hlw⟩ : ∃ lw, lw = sumN (M.parts.map fun a => least a.1 (typeOf a.2 v)) :=
    ⟨_, rfl⟩
  have hLW : sumN ((s.parts.zip (M.parts.map fun a => typeOf a.2 v)).map
      fun x => least x.1 x.2) = lw := by
    rw [hzip, List.map_map, hlw]
    rfl
  -- a word of least weight in `v + sub`
  obtain ⟨u0, hu0, hw0⟩ : ∃ u ∈ M.sub, Theory.HermitianCode.weight (v + u) = lw := by
    have : ∀ a ∈ M.parts, ∃ k, partCnt a.1 k (typeOf a.2 v) ≠ 0 ∧
        sumN k = least a.1 (typeOf a.2 v) := by
      intro a _
      obtain ⟨x, hx, -, h0⟩ := partCnt_ne_zero.mp (own_key a hv)
      obtain ⟨y, hy, hy0, hyl⟩ := least_mem ⟨x, hx, h0⟩
      exact ⟨y.1, partCnt_ne_zero.mpr ⟨y, hy, rfl, hy0⟩, hyl⟩
    obtain ⟨ks, hks⟩ := exists_forall₂ M.parts this
    obtain ⟨u, hu, hgw⟩ := realize M.parts M.disjoint hok hv (hks.imp fun _ _ h => h.1)
    refine ⟨u, hu, ?_⟩
    rw [weight_eq_sumN M.parts M.disjoint M.cover, hgw, ← sumN_map_sumN,
      map_eq_of_forall₂ (hks.imp fun _ _ h => h.2), hlw]
  have hx0 : v + u0 ∈ D := D.add_mem hv (subL_le M.parts hu0)
  have heven : lw % 2 = 0 := by
    have h2 : 2 * (Theory.HermitianCode.weight (v + u0) / 2) =
        Theory.HermitianCode.weight (v + u0) := even_weight hD.iso ⟨v + u0, hx0⟩
    omega
  have hsub_of : ∀ u ∈ M.sub, v + u ∈ M.sub → v ∈ M.sub := fun u hu hx => by
    simpa using M.sub.sub_mem hx hu
  have hzero_of : v ∈ M.sub → ∀ a ∈ M.parts, isZeroType a.1 (typeOf a.2 v) = true := by
    intro hvs a ha
    obtain ⟨y, hy, hyv⟩ := restrict_sub M.parts M.disjoint hvs ha
    exact (isZeroType_iff a hv).mpr ⟨-y, a.2.sub.neg_mem hy, fun i hi => by
      rw [hyv i hi, Pi.neg_apply, add_neg_cancel]⟩
  have hlw0 : v ∈ M.sub → lw = 0 := by
    intro hvs
    rw [hlw, List.map_congr_left (fun a ha => least_zero (hzero_of hvs a ha))]
    simp [sumN_eq_sum]
  have hc2 : lw = 0 ∨ m ≤ lw := by
    by_contra hcon
    push Not at hcon
    have hxne : v + u0 ≠ 0 := by
      intro h0
      rw [h0] at hw0
      have : Theory.HermitianCode.weight (0 : ι → Letter) = 0 := by simp [Theory.HermitianCode.weight]
      exact hcon.1 (hw0 ▸ this)
    exact hcon.1 (hlw0 (hsub_of u0 hu0 (hmin (v + u0) hx0 hxne (by omega))))
  have hc3 : m = 4 → lw = 4 → ∀ a ∈ M.parts.dropLast, isZeroType a.1 (typeOf a.2 v) = true := by
    intro hm4 hl4 a ha
    by_contra hz
    have haL : a ∈ M.parts := List.mem_of_mem_dropLast ha
    have hmeet : ∃ i ∈ a.2.sites, (v + u0) i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y, hy, hyu⟩ := restrict_sub M.parts M.disjoint hu0 haL
      exact hz ((isZeroType_iff a hv).mpr ⟨y, hy, fun i hi => by
        rw [← hyu i hi]; exact hcon i hi⟩)
    have hxs := h4 hm4 (v + u0) hx0 (by omega) ⟨a, ha, hmeet⟩
    have := hlw0 (hsub_of u0 hu0 hxs)
    omega
  have hc4 : ∀ e ∈ ex, ((e.2 && isUnit s.parts (M.parts.map fun a => typeOf a.2 v)) ||
      !colHas e.1 s.parts (M.parts.map fun a => typeOf a.2 v)) = true := by
    intro e he
    cases hch : colHas e.1 s.parts (M.parts.map fun a => typeOf a.2 v)
    · simp
    · rw [hfst] at hch
      obtain ⟨u, hu, htest⟩ := colHas_sound M.parts M.disjoint hok hne h1 hv e.1 hch
      obtain ⟨he2, hxs⟩ := hex e he (v + u) (D.add_mem hv (subL_le M.parts hu)) htest
      have hz := hzero_of (hsub_of u hu hxs)
      have hunit : isUnit s.parts (M.parts.map fun a => typeOf a.2 v) = true := by
        unfold isUnit
        rw [hzip, List.all_map, List.all_eq_true]
        exact hz
      simp [he2, hunit]
  have b1 : (lw % 2 == 0) = true := by simpa using heven
  have b2 : (lw == 0 || decide (m ≤ lw)) = true := by
    rcases hc2 with h | h <;> simp [h]
  have b3 : (!(m == 4 && lw == 4 && ((s.parts.zip (M.parts.map fun a => typeOf a.2 v)).dropLast.any
      fun x => !isZeroType x.1 x.2))) = true := by
    rw [hzip, ← List.map_dropLast]
    by_cases hm4 : m = 4
    · by_cases hl4 : lw = 4
      · have := hc3 hm4 hl4
        have hany : ((M.parts.dropLast.map fun a => (a.1, typeOf a.2 v)).any
            fun x => !isZeroType x.1 x.2) = false := by
          rw [List.any_map, List.any_eq_false]
          intro a ha
          simp [this a ha]
        rw [hany]
        simp
      · simp [hl4]
    · simp [hm4]
  have b4 : (ex.all fun e => (e.2 && isUnit s.parts (M.parts.map fun a => typeOf a.2 v)) ||
      !colHas e.1 s.parts (M.parts.map fun a => typeOf a.2 v)) = true :=
    List.all_eq_true.mpr hc4
  unfold keepCol
  simp only [hLW]
  simp only [b1, b2, b3, b4, Bool.and_self]

open FilterAux DecompAux in
/-- **The cap row is nonnegative** when the last part (the unmarked sites) has the
zero subcode and carries at most `3 cap` weight-four words of `D`. -/
theorem Marking.cap_nonneg (M : Marking D s root) (hD : SelfDual D) (hs : sysOK s = true)
    (cap : ℕ) (hc : capOK cap s = true) (hcol : ∀ v ∈ D, M.colOf v ∈ s.cols)
    (hrest : ∃ a, M.parts.getLast? = some a ∧ a.2.sub = ⊥)
    (hcount : (by classical exact (Finset.univ.filter fun x : ι → Letter =>
        x ∈ D ∧ Theory.HermitianCode.weight x = 4 ∧
          ∀ a ∈ M.marked, ∀ i ∈ a.2.sites, x i = 0).card) ≤ 3 * cap) :
    0 ≤ (s.cols.map fun c => M.weight c * caprow s c).sum := by
  classical
  have hok : ∀ a ∈ M.parts, partOK a.1 = true := fun a ha =>
    sysOK_partOK hs a.1 (M.fst ▸ List.mem_map_of_mem ha)
  obtain ⟨aL, hlast, hbot⟩ := hrest
  obtain ⟨L', hL'⟩ : ∃ L', M.parts = L' ++ [aL] := by
    rcases List.eq_nil_or_concat M.parts with h | ⟨L', b, h⟩
    · rw [h] at hlast
      simp at hlast
    · rw [h, List.concat_eq_append, List.getLast?_concat] at hlast
      cases hlast
      exact ⟨L', by rw [h, List.concat_eq_append]⟩
  have hdisj := M.disjoint
  rw [hL', List.pairwise_append] at hdisj
  have hokL : partOK aL.1 = true := hok aL (by rw [hL']; simp)
  have hmarked : M.marked = L' := by
    unfold Marking.marked
    rw [hL', List.dropLast_concat]
  -- the cap row column by column
  let val : List ℕ → ℤ := fun ts => if isUnit s.parts ts then 3 * (cap : ℤ)
    else if isA4 s.parts ts then -1 else 0
  have e1 : (s.cols.map fun c => M.weight c * caprow s c) =
      s.cols.map fun c => M.weight c * val (digits s.parts c) :=
    List.map_congr_left fun c hcs => by rw [caprow_eq hc hcs (sysOK_cols_lt hs c hcs)]
  rw [e1, sum_cols_weight M hs hcol (fun c => val (digits s.parts c))]
  have hdig : ∀ v ∈ D, digits s.parts (M.colOf v) = M.parts.map fun a => typeOf a.2 v :=
    fun v hv => by
      rw [Marking.colOf, ← M.fst,
        digits_colOfAux M.parts v (fun a _ => (typeOf_spec a.2 hv).1)]
  have hzip : ∀ v, s.parts.zip (M.parts.map fun a => typeOf a.2 v) =
      M.parts.map fun a => (a.1, typeOf a.2 v) := fun v => by
    rw [← M.fst]
    exact List.zip_map'
  -- the sets
  set Dset := Finset.univ.filter fun v : ι → Letter => v ∈ D with hDset
  set S := Finset.univ.filter fun v : ι → Letter => v ∈ M.sub with hS
  set T := Finset.univ.filter fun x : ι → Letter =>
    x ∈ D ∧ Theory.HermitianCode.weight x = 4 ∧
      ∀ a ∈ M.marked, ∀ i ∈ a.2.sites, x i = 0 with hT
  have hTc : T.card ≤ 3 * cap := hcount
  set U := Dset.filter fun v => isUnit s.parts (digits s.parts (M.colOf v)) = true with hU
  set A := Dset.filter fun v => isA4 s.parts (digits s.parts (M.colOf v)) = true with hA
  -- the marked subcode is in the unit column
  have hSU : S ⊆ U := by
    intro v hvS
    have hvs : v ∈ M.sub := (Finset.mem_filter.mp hvS).2
    have hv : v ∈ D := subL_le M.parts hvs
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
    rw [hdig v hv]
    unfold isUnit
    rw [hzip, List.all_map, List.all_eq_true]
    intro a ha
    obtain ⟨y, hy, hyv⟩ := restrict_sub M.parts M.disjoint hvs ha
    exact (isZeroType_iff a hv).mpr ⟨-y, a.2.sub.neg_mem hy, fun i hi => by
      rw [hyv i hi, Pi.neg_apply, add_neg_cancel]⟩
  -- words of the unmarked tetrad columns: a weight-four word plus the marked subcode
  have hAT : A ⊆ (T ×ˢ S).image fun p => p.1 + p.2 := by
    intro v hvA
    obtain ⟨hvD, hv4⟩ := Finset.mem_filter.mp hvA
    have hv : v ∈ D := (Finset.mem_filter.mp hvD).2
    rw [hdig v hv] at hv4
    unfold isA4 at hv4
    rw [hzip, hL', List.map_append, List.map_singleton, List.dropLast_concat,
      List.getLast?_concat, Option.any_some, Bool.and_eq_true, List.all_map,
      List.all_eq_true, beq_iff_eq] at hv4
    obtain ⟨hz, hl4⟩ := hv4
    have hag : ∀ a ∈ L', ∃ y ∈ a.2.sub, ∀ i ∈ a.2.sites, v i = y i := by
      intro a ha
      obtain ⟨y, hy, hy0⟩ := (isZeroType_iff a hv).mp (hz a ha)
      exact ⟨-y, a.2.sub.neg_mem hy, fun i hi => by
        rw [Pi.neg_apply]; exact eq_neg_of_add_eq_zero_left (hy0 i hi)⟩
    obtain ⟨m, hm, hmv⟩ := agree_sub L' hdisj.1 v hag
    have hmM : m ∈ M.sub := by
      show m ∈ subL M.parts
      rw [hL']
      exact subL_append_le L' [aL] hm
    have hmL : ∀ i ∈ aL.2.sites, m i = 0 := fun i hi =>
      subL_supp L' hm i (fun b hb hib =>
        Finset.disjoint_left.mp (hdisj.2.2 b hb aL (List.mem_singleton_self aL)) hib hi)
    have hvm : v - m ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.sub_mem hv (subL_le _ hmM), ?_, ?_⟩
      · rw [weight_eq_sumN M.parts M.disjoint M.cover, hL', gwL_append, sumN_append,
          sumN_gwL_zero L' (fun a ha i hi => by rw [Pi.sub_apply, hmv a ha i hi, sub_self]),
          zero_add, gwL_cons]
        show sumN (localProfile aL.2.sites aL.2.grp aL.1.dims.length (v - m) ++ []) = 4
        rw [List.append_nil, localProfile_congr _ _ _ (fun i hi => by rw [Pi.sub_apply, hmL i hi, sub_zero]),
          ← least_bot aL hokL hbot hv]
        exact hl4
      · intro a ha i hi
        rw [hmarked] at ha
        rw [Pi.sub_apply, hmv a ha i hi, sub_self]
    exact Finset.mem_image.mpr ⟨(v - m, m), Finset.mem_product.mpr ⟨hvm, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hmM⟩⟩, sub_add_cancel v m⟩
  -- the count
  have hpt : ∀ v ∈ Dset, (if isUnit s.parts (digits s.parts (M.colOf v)) = true
      then 3 * (cap : ℤ) else 0) -
      (if isA4 s.parts (digits s.parts (M.colOf v)) = true then 1 else 0) ≤
      val (digits s.parts (M.colOf v)) := by
    intro v _
    simp only [val]
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  have i1 : (S.card : ℤ) ≤ U.card := by exact_mod_cast Finset.card_le_card hSU
  have i2 : (A.card : ℤ) ≤ T.card * S.card := by
    have := (Finset.card_le_card hAT).trans
      (Finset.card_image_le.trans (Finset.card_product T S).le)
    exact_mod_cast this
  have i3 : (T.card : ℤ) ≤ 3 * cap := by exact_mod_cast hTc
  have i4 := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℤ) ≤ 3 * cap)
  have i5 := mul_le_mul_of_nonneg_right i3 (by positivity : (0 : ℤ) ≤ S.card)
  linarith

end Bound27
