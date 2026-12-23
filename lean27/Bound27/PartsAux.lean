import Bound27.Decomp
import Bound27.Tetrads
import Bound27.Profiles

/-!
# Helpers for the local parts

* The positions of a part (local weights bounded by the group sizes) and the comparison of
  types with count functions at every position (`hasAll`: row by row with `rowsOK`, else
  type by type with `hasType`; `hasInd` for indicator types); `covers_of` turns such a
  comparison into the `covers` field of a `LocalPart`.
* Embedded blocks: the local counts of a monomial image of a block are its coset counts.
* Coefficient lists, their products and multisets of profiles (`pmul`, `polyOf`, `msets`),
  and the count of a sum of subcodes with disjoint supports.
* Monomial symmetries of the standard blocks.
-/

namespace Bound27
open Theory.HermitianCode Check
set_option linter.unusedSectionVars false

/-! ## Comparing types with count functions -/

/-- The local weights `u` with `u_g ≤ ds_g` for every group `g`. -/
def positions : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (List.range (n+1)).flatMap fun a => (positions ns).map (a :: ·)

/-- Type `ty` of `p` as a vector over the positions. -/
def typeCol (p : Part) (ty : ℕ) : List ℕ := (positions p.dims).map fun u => partCnt p u ty

/-- Type `ty` of `p` has the counts `F` at every position. -/
def isType (p : Part) (F : List ℕ → ℕ) (ty : ℕ) : Bool :=
  decide (ty < ntypes p) && typeCol p ty == (positions p.dims).map F

/-- Some type of `p` has the counts `F` at every position; type `hint` is tried first. -/
def hasType (p : Part) (F : List ℕ → ℕ) (hint : ℕ) : Bool :=
  isType p F hint || (List.range (ntypes p)).any (isType p F)

/-- Every key of `p` is a position. -/
def keysOK (p : Part) : Bool := p.keys.all fun k => decide (k ∈ positions p.dims)

/-- The indicator of one local weight. -/
def ind (u : List ℕ) (u' : List ℕ) : ℕ := if u' = u then 1 else 0

/-- Type `ty` of `p` has a single word, of local weight `u` (checked entry by entry). -/
def isInd (p : Part) (u : List ℕ) (ty : ℕ) : Bool :=
  decide (ty < ntypes p) && decide (p.keys.length ≤ p.counts.length) && p.keys.count u == 1 &&
    (p.keys.zip p.counts).all fun x => x.2.getD ty 0 == if x.1 = u then 1 else 0

/-- Some type of `p` has a single word, of local weight `u`; type `hint` is tried first. -/
def hasInd (p : Part) (u : List ℕ) (hint : ℕ) : Bool :=
  isInd p u hint || (List.range (ntypes p)).any (isInd p u)

/-- Row by row: the keys of `p` are distinct and each has a row of counts; at every key `k`
the counts of the first `Fs.length` types are `Fs.map (· k)`; at every position that is not a
key every `F ∈ Fs` vanishes. Then type `i` has the counts `Fs[i]`. -/
def rowsOK (p : Part) (Fs : List (List ℕ → ℕ)) : Bool :=
  decide (Fs.length ≤ ntypes p) && decide (p.keys.length ≤ p.counts.length) &&
  decide p.keys.Nodup &&
  (p.keys.zip p.counts).all (fun x => x.2.take Fs.length == Fs.map (· x.1)) &&
  (positions p.dims).all fun u => decide (u ∈ p.keys) || Fs.all fun F => F u == 0

/-- `f a i` for the elements `a` of a list, `i` counting from `i₀`. -/
def allIdx {α : Type*} (f : α → ℕ → Bool) : List α → ℕ → Bool
  | [], _ => true
  | a :: l, i => f a i && allIdx f l (i+1)

/-- Every `F ∈ Fs` is the count function of some type: row by row with the types in the
order of `Fs` (`rowsOK`), else type by type, the type of the same index first. -/
def hasAll (p : Part) (Fs : List (List ℕ → ℕ)) : Bool :=
  rowsOK p Fs || allIdx (fun F i => hasType p F i) Fs 0

/-- The count of a profile at a local weight of the part: the profile's keys are
`[root weight, rest weight]`; without `mark` the part's key is `[rest weight]`. -/
def profFun (mark : Bool) (P : Profile) (u : List ℕ) : ℕ := P.get (if mark then u else 0 :: u)

/-- The part `p` has the groups `[1, n-1]` (`mark`) or `[n]` of a block on `n` sites, and a
type for every profile of `L` (the types in the order of `L` are tried first). -/
def profilesOK (n : ℕ) (L : List Profile) (mark : Bool) (p : Part) : Bool :=
  p.dims == (if mark then [1, n - 1] else [n]) && keysOK p && hasAll p (L.map (profFun mark))

/-! ## Coefficient lists and multisets of profiles -/

/-- Product of two coefficient lists. -/
def pmul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => padd (q.map (a * ·)) (0 :: pmul p q)

/-- The weight coefficients of an unmarked profile on `n` sites. -/
def polyOf (n : ℕ) (P : Profile) : List ℕ := (List.range (n+1)).map fun b => P.get [0, b]

/-- The multisets of `m` elements of a list, as lists in the order of the list; the order of
the multisets is that of Python's `combinations_with_replacement`. -/
def msets {α : Type*} : List α → ℕ → List (List α)
  | [], 0 => [[]]
  | [], _+1 => []
  | a :: l, m => (List.range (m+1)).flatMap fun j => (msets l j).map (List.replicate (m - j) a ++ ·)

/-- The weight coefficients of a coset of several unmarked blocks with the given profiles. -/
def prodList (n : ℕ) (Qs : List Profile) : List ℕ := (Qs.map (polyOf n)).foldr pmul [1]

/-- The part `p` has one group of `m * n` sites, and a type for every product of `m` unmarked
profiles of `L` (the types in the order of the multisets are tried first). -/
def mergedOK (n : ℕ) (L : List Profile) (m : ℕ) (p : Part) : Bool :=
  p.dims == [m * n] && keysOK p &&
  hasAll p (((msets L m).map (prodList n)).map fun q u => q.getD (u.headD 0) 0)

theorem mem_positions : ∀ {ds u : List ℕ}, u ∈ positions ds ↔ List.Forall₂ (· ≤ ·) u ds
  | [], u => by simp [positions]
  | n :: ns, u => by
    simp only [positions, List.mem_flatMap, List.mem_range, List.mem_map,
      List.forall₂_cons_right_iff, mem_positions]
    constructor
    · rintro ⟨a, ha, u', hu', rfl⟩; exact ⟨a, u', by omega, hu', rfl⟩
    · rintro ⟨a, u', ha, hu', rfl⟩; exact ⟨a, by omega, u', hu', rfl⟩

theorem length_of_mem_positions {ds u : List ℕ} (h : u ∈ positions ds) : u.length = ds.length :=
  (mem_positions.mp h).length_eq

theorem partCnt_eq_zero {p : Part} {u : List ℕ} (h : u ∉ p.keys) (t : ℕ) : partCnt p u t = 0 := by
  unfold partCnt
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [if_neg]
  rintro rfl
  exact h (List.of_mem_zip hy).1

theorem keysOK_spec {p : Part} (h : keysOK p = true) {u : List ℕ} (hu : u ∈ p.keys) :
    u ∈ positions p.dims := by
  unfold keysOK at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h u hu)

theorem isType_spec {p : Part} {F : List ℕ → ℕ} {ty : ℕ} (h : isType p F ty = true) :
    ty < ntypes p ∧ ∀ u ∈ positions p.dims, partCnt p u ty = F u := by
  unfold isType typeCol at h
  rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  exact ⟨h.1, List.map_inj_left.mp h.2⟩

theorem hasType_spec {p : Part} {F : List ℕ → ℕ} {hint : ℕ} (h : hasType p F hint = true) :
    ∃ ty < ntypes p, ∀ u ∈ positions p.dims, partCnt p u ty = F u := by
  unfold hasType at h
  rw [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨ty, -, h⟩
  · exact ⟨hint, isType_spec h⟩
  · exact ⟨ty, isType_spec h⟩

theorem sum_ite_eq_count (l : List (List ℕ × List ℕ)) (u : List ℕ) :
    (l.map fun x => if x.1 = u then 1 else 0).sum = (l.map Prod.fst).count u := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.count_cons]
    by_cases h : x.1 = u <;> simp [h, add_comm]

theorem isInd_spec {p : Part} {u : List ℕ} {ty : ℕ} (h : isInd p u ty = true) :
    ty < ntypes p ∧ ∀ u', partCnt p u' ty = ind u u' := by
  unfold isInd at h
  simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hty, hlen⟩, hcount⟩, hall⟩ := h
  refine ⟨hty, fun u' => ?_⟩
  unfold partCnt ind
  have hmap : ((p.keys.zip p.counts).map fun x => if x.1 = u' then x.2.getD ty 0 else 0) =
      (p.keys.zip p.counts).map fun x => if x.1 = u' then (if x.1 = u then 1 else 0) else 0 :=
    List.map_congr_left fun x hx => by rw [hall x hx]
  rw [hmap]
  by_cases hu : u' = u
  · subst hu
    rw [if_pos rfl]
    have h2 : ((p.keys.zip p.counts).map fun x =>
        if x.1 = u' then (if x.1 = u' then 1 else 0) else 0) =
        (p.keys.zip p.counts).map fun x => if x.1 = u' then 1 else 0 :=
      List.map_congr_left fun x _ => by split_ifs <;> rfl
    rw [h2, sum_ite_eq_count, List.map_fst_zip hlen, hcount]
  · rw [if_neg hu]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.symm.trans h2) hu

theorem hasInd_spec {p : Part} {u : List ℕ} {hint : ℕ} (h : hasInd p u hint = true) :
    ∃ ty < ntypes p, ∀ u', partCnt p u' ty = ind u u' := by
  unfold hasInd at h
  rw [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨ty, -, h⟩
  · exact ⟨hint, isInd_spec h⟩
  · exact ⟨ty, isInd_spec h⟩

theorem allIdx_spec {α : Type*} {f : α → ℕ → Bool} :
    ∀ {l : List α} {i : ℕ}, allIdx f l i = true → ∀ a ∈ l, ∃ j, f a j = true
  | [], _, _, a, ha => absurd ha (List.not_mem_nil)
  | b :: l, i, h, a, ha => by
    rw [allIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨i, h.1⟩
    · exact allIdx_spec h.2 a ha

theorem rowsOK_spec {p : Part} {Fs : List (List ℕ → ℕ)} (h : rowsOK p Fs = true) :
    ∀ F ∈ Fs, ∃ ty < ntypes p, ∀ u ∈ positions p.dims, partCnt p u ty = F u := by
  unfold rowsOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hn, hlen⟩, hnd⟩, hrow⟩, hcomp⟩ := h
  intro F hF
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hF
  refine ⟨i, by omega, fun u hu => ?_⟩
  by_cases hk : u ∈ p.keys
  · have hterm : ∀ x ∈ p.keys.zip p.counts, (if x.1 = u then x.2.getD i 0 else 0) =
        Fs[i] u * (if x.1 = u then 1 else 0) := by
      intro x hx
      by_cases hxu : x.1 = u
      · rw [if_pos hxu, if_pos hxu, mul_one, ← hxu]
        have := congrArg (fun l => l.getD i 0) (hrow x hx)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_map,
          List.getElem?_eq_getElem hi] at this
        exact this
      · rw [if_neg hxu, if_neg hxu, mul_zero]
    unfold partCnt
    rw [List.map_congr_left hterm, List.sum_map_mul_left, sum_ite_eq_count, List.map_fst_zip hlen,
      List.count_eq_one_of_mem hnd hk, mul_one]
  · rw [partCnt_eq_zero hk]
    exact ((hcomp u hu).resolve_left hk _ (List.getElem_mem hi)).symm

theorem hasAll_spec {p : Part} {Fs : List (List ℕ → ℕ)} (h : hasAll p Fs = true) :
    ∀ F ∈ Fs, ∃ ty < ntypes p, ∀ u ∈ positions p.dims, partCnt p u ty = F u := by
  unfold hasAll at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact rowsOK_spec h
  · intro F hF
    obtain ⟨i, hi⟩ := allIdx_spec h F hF
    exact hasType_spec hi

theorem profilesOK_spec {n : ℕ} {L : List Profile} {mark : Bool} {p : Part}
    (h : profilesOK n L mark p = true) :
    p.dims = (if mark then [1, n - 1] else [n]) ∧ keysOK p = true ∧
      ∀ P ∈ L, ∃ ty < ntypes p, ∀ u ∈ positions p.dims, partCnt p u ty = profFun mark P u := by
  unfold profilesOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, fun P hP => hasAll_spec h.2 _ (List.mem_map_of_mem hP)⟩

/-! ## The `covers` field from a comparison -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem wtOn_le (S : Finset ι) (x : ι → Letter) : wtOn S x ≤ S.card := Finset.card_filter_le _ _

theorem localProfile_mem {sites : Finset ι} {grp : ι → ℕ} {ds : List ℕ}
    (hs : ∀ k < ds.length, (sites.filter (grp · = k)).card = ds.getD k 0) (x : ι → Letter) :
    localProfile sites grp ds.length x ∈ positions ds := by
  rw [mem_positions, List.forall₂_iff_get]
  refine ⟨by simp [localProfile], fun i h₁ h₂ => ?_⟩
  simp only [localProfile, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  have := hs i h₂
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some] at this
  rw [← this]
  exact wtOn_le _ _

theorem localCount_eq_zero {U : Submodule Letter (ι → Letter)} {sites : Finset ι} {grp : ι → ℕ}
    {ds : List ℕ} (hs : ∀ k < ds.length, (sites.filter (grp · = k)).card = ds.getD k 0)
    (v : ι → Letter) {w : List ℕ} (hw : w ∉ positions ds) :
    localCount U sites grp ds.length v w = 0 := by
  classical
  unfold localCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - ⟨-, h⟩
  exact hw (h ▸ localProfile_mem hs (v + u))

/-- `covers` for one word `v`, from a count function `F` that some type of `p` has. -/
theorem covers_of {p : Part} {U : Submodule Letter (ι → Letter)} {sites : Finset ι} {grp : ι → ℕ}
    (hs : ∀ k < p.dims.length, (sites.filter (grp · = k)).card = p.dims.getD k 0)
    (hk : keysOK p = true) {v : ι → Letter} {F : List ℕ → ℕ}
    (hF : ∀ w ∈ positions p.dims, localCount U sites grp p.dims.length v w = F w)
    (hT : ∃ ty < ntypes p, ∀ u ∈ positions p.dims, partCnt p u ty = F u) :
    ∃ t < ntypes p, ∀ w : List ℕ, w.length = p.dims.length →
      localCount U sites grp p.dims.length v w = partCnt p w t := by
  obtain ⟨t, ht, h⟩ := hT
  refine ⟨t, ht, fun w _ => ?_⟩
  by_cases hw : w ∈ positions p.dims
  · rw [hF w hw, h w hw]
  · rw [localCount_eq_zero hs v hw, partCnt_eq_zero (fun hk' => hw (keysOK_spec hk hk'))]

/-! ## Subcode zero -/

theorem localCount_bot (sites : Finset ι) (grp : ι → ℕ) (k : ℕ) (v : ι → Letter) (w : List ℕ) :
    localCount ⊥ sites grp k v w = if localProfile sites grp k v = w then 1 else 0 := by
  classical
  unfold localCount
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Submodule.mem_bot]
    constructor
    · exact fun h' => h'.1
    · rintro rfl; exact ⟨rfl, by rw [add_zero, h]⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro u - ⟨hu, h'⟩
    rw [Submodule.mem_bot] at hu
    subst hu
    rw [add_zero] at h'
    exact h h'

theorem localProfile_const_one (S : Finset ι) (x : ι → Letter) :
    localProfile S (fun _ => 0) 1 x = [wtOn S x] := by
  simp [localProfile]

/-! ## Embedded blocks -/

namespace Embed
variable {n : ℕ} (e : Embed n ι)

theorem pull_add (z z' : ι → Letter) : e.pull (z + z') = e.pull z + e.pull z' :=
  funext fun i => by simp [pull, mul_add]

theorem card_filter_image (P : ι → Prop) [DecidablePred P] :
    ((Finset.univ.image e.site).filter P).card = (Finset.univ.filter fun i => P (e.site i)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ e.inj]

theorem wtOn_image_filter (P : ι → Prop) [DecidablePred P] (z : ι → Letter) :
    wtOn ((Finset.univ.image e.site).filter P) z =
      (Finset.univ.filter fun i => P (e.site i) ∧ e.pull z i ≠ 0).card := by
  unfold wtOn
  rw [Finset.filter_filter, card_filter_image]
  congr 1
  exact Finset.filter_congr fun i _ => by rw [e.pull_ne]

theorem image_supp (U : Code (Fin n)) :
    ∀ x ∈ e.image U, ∀ i ∉ Finset.univ.image e.site, x i = 0 := by
  intro x hx i hi
  obtain ⟨u, -, rfl⟩ := Submodule.mem_map.mp hx
  exact e.toLin_off u fun j hj => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)

theorem card_image : (Finset.univ.image e.site).card = n := by
  rw [Finset.card_image_of_injective _ e.inj, Finset.card_univ, Fintype.card_fin]

end Embed

theorem profile_eq_filter {n b : ℕ} (g : Fin n → Fin b) (y : Fin n → Letter) (j : Fin b) :
    profile g y j = (Finset.univ.filter fun i => g i = j ∧ y i ≠ 0).card := by
  unfold profile wtOn group
  rw [Finset.filter_filter]

theorem profile_markGroups_false_zero {n : ℕ} (y : Fin n → Letter) :
    profile (markGroups n false) y 0 = 0 := by
  rw [profile_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨h, -⟩
  simp [markGroups] at h

theorem profile_markGroups_false_one {n : ℕ} (y : Fin n → Letter) :
    profile (markGroups n false) y 1 = (Finset.univ.filter fun i => y i ≠ 0).card := by
  rw [profile_eq_filter]
  congr 1
  exact Finset.filter_congr fun i _ => by simp [markGroups]

theorem profile_markGroups_true {n : ℕ} (y : Fin n → Letter) (j : Fin 2) :
    profile (markGroups n true) y j =
      (Finset.univ.filter fun i => (if i.val = 0 then 0 else 1) = j.val ∧ y i ≠ 0).card := by
  rw [profile_eq_filter]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  simp only [markGroups, true_and]
  fin_cases j <;> split_ifs <;> simp

/-- Counts on a marked block: the root is group 0, the other sites group 1. -/
theorem localCount_block_true {n : ℕ} (e : Embed n ι) (U : Code (Fin n)) {grp : ι → ℕ}
    (hg : ∀ i, grp (e.site i) = if i.val = 0 then 0 else 1) (v : ι → Letter) (a b : ℕ) :
    localCount (e.image U) (Finset.univ.image e.site) grp 2 v [a, b] =
      cosetCount U (markGroups n true) (e.pull v) ![a, b] := by
  have hprof : ∀ u : Fin n → Letter,
      localProfile (Finset.univ.image e.site) grp 2 (v + e.toLin u) =
        [profile (markGroups n true) (e.pull v + u) 0,
          profile (markGroups n true) (e.pull v + u) 1] := by
    intro u
    simp only [localProfile, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, profile_markGroups_true, e.wtOn_image_filter, hg,
      e.pull_add, e.pull_toLin]
    rfl
  unfold localCount cosetCount
  symm
  refine Finset.card_bij (fun u _ => e.toLin u.val) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨e.toLin_mem_image u.2, ?_⟩
    rw [hprof, hu]
    rfl
  · intro u _ u' _ h
    exact Subtype.ext (e.toLin_injective h)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx.1
    refine ⟨⟨u, hu⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 := hx.2
    rw [hprof] at h2
    simp only [List.cons.injEq, and_true] at h2
    funext j
    fin_cases j
    · exact h2.1
    · exact h2.2

/-- Counts on an unmarked block: one group. -/
theorem localCount_block_false {n : ℕ} (e : Embed n ι) (U : Code (Fin n)) {grp : ι → ℕ}
    (hg : ∀ i, grp (e.site i) = 0) (v : ι → Letter) (b : ℕ) :
    localCount (e.image U) (Finset.univ.image e.site) grp 1 v [b] =
      cosetCount U (markGroups n false) (e.pull v) ![0, b] := by
  have hprof : ∀ u : Fin n → Letter,
      localProfile (Finset.univ.image e.site) grp 1 (v + e.toLin u) =
        [profile (markGroups n false) (e.pull v + u) 1] := by
    intro u
    simp only [localProfile, List.range_one, List.map_cons, List.map_nil,
      profile_markGroups_false_one, e.wtOn_image_filter, hg, true_and, e.pull_add, e.pull_toLin]
  unfold localCount cosetCount
  symm
  refine Finset.card_bij (fun u _ => e.toLin u.val) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨e.toLin_mem_image u.2, ?_⟩
    rw [hprof, hu]
    rfl
  · intro u _ u' _ h
    exact Subtype.ext (e.toLin_injective h)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx.1
    refine ⟨⟨u, hu⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 := hx.2
    rw [hprof] at h2
    simp only [List.cons.injEq, and_true] at h2
    funext j
    fin_cases j
    · exact profile_markGroups_false_zero _
    · exact h2

/-- The pullback of a word of `D` is orthogonal to a block of `D`. -/
theorem orth_pull {D : Code ι} (hD : SelfDual D) {n : ℕ} {U : Code (Fin n)} (e : Embed n ι)
    (hle : e.image U ≤ D) {v : ι → Letter} (hv : v ∈ D) : Orth U (e.pull v) := by
  intro u hu
  rw [← e.inner_toLin]
  exact hD.iso _ (hle (e.toLin_mem_image hu)) _ hv

/-- The group sizes of a block. -/
theorem block_sizes {n : ℕ} (hn : 0 < n) (e : Embed n ι) (mark : Bool) {grp : ι → ℕ}
    (hg : ∀ i, grp (e.site i) = if mark then (if i.val = 0 then 0 else 1) else 0) {p : Part}
    (hdims : p.dims = if mark then [1, n - 1] else [n]) :
    ∀ k < p.dims.length, ((Finset.univ.image e.site).filter (grp · = k)).card = p.dims.getD k 0 := by
  intro k hk
  rw [e.card_filter_image]
  simp only [hg]
  cases mark
  · simp only [Bool.false_eq_true, if_false] at hdims ⊢
    rw [hdims] at hk ⊢
    obtain rfl : k = 0 := by simpa using hk
    simp
  · simp only [if_true] at hdims ⊢
    rw [hdims] at hk ⊢
    have h0 : (Finset.univ.filter fun i : Fin n => i.val = 0) = {⟨0, hn⟩} := by
      ext i; simp [Fin.ext_iff]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => i.val = 0)
    rw [h0, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hsplit
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp only [List.getD_cons_zero]
      rw [← Finset.card_singleton (⟨0, hn⟩ : Fin n), ← h0]
      congr 1
      exact Finset.filter_congr fun i _ => by split_ifs <;> simp_all
    · simp only [List.getD_cons_succ, List.getD_cons_zero]
      have : (Finset.univ.filter fun i : Fin n => (if i.val = 0 then 0 else 1) = 1) =
          Finset.univ.filter fun i => ¬ i.val = 0 :=
        Finset.filter_congr fun i _ => by split_ifs <;> simp_all
      rw [this]
      omega

/-- The groups of a block are below its number of groups. -/
theorem block_grp_lt {n : ℕ} (e : Embed n ι) (mark : Bool) {grp : ι → ℕ}
    (hg : ∀ i, grp (e.site i) = if mark then (if i.val = 0 then 0 else 1) else 0) {p : Part}
    {m : ℕ} (hdims : p.dims = if mark then [1, m] else [n]) :
    ∀ i ∈ Finset.univ.image e.site, grp i < p.dims.length := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
  rw [hg, hdims]
  cases mark <;> split_ifs <;> simp

/-- The coset counts of a block embedded in `D` match a type of a part that passes
`profilesOK` for the block's profiles. -/
theorem block_covers {D : Code ι} (hD : SelfDual D) {n : ℕ} (hn : 0 < n) (U : Code (Fin n))
    (L : List Profile) (mark : Bool)
    (hL : ∀ v, Orth U v → ∃ P ∈ L, ∀ w : Fin 2 → ℕ,
      cosetCount U (markGroups n mark) v w = P.get [w 0, w 1])
    (e : Embed n ι) (hle : e.image U ≤ D) {grp : ι → ℕ}
    (hg : ∀ i, grp (e.site i) = if mark then (if i.val = 0 then 0 else 1) else 0)
    (p : Part) (hp : profilesOK n L mark p = true) :
    ∀ v ∈ D, ∃ t < ntypes p, ∀ w : List ℕ, w.length = p.dims.length →
      localCount (e.image U) (Finset.univ.image e.site) grp p.dims.length v w = partCnt p w t := by
  intro v hv
  obtain ⟨hdims, hk, hall⟩ := profilesOK_spec hp
  obtain ⟨P, hPL, hP⟩ := hL _ (orth_pull hD e hle hv)
  refine covers_of (block_sizes hn e mark hg hdims) hk (fun w hw => ?_) (hall P hPL)
  have hlen := length_of_mem_positions hw
  cases mark
  · simp only [Bool.false_eq_true, if_false] at hdims hg
    rw [hdims] at hlen ⊢
    match w, hlen with
    | [b], _ =>
      rw [List.length_singleton, localCount_block_false e U hg v b, hP]
      rfl
  · simp only [if_true] at hdims hg
    rw [hdims] at hlen ⊢
    match w, hlen with
    | [a, b], _ =>
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]
      rw [localCount_block_true e U hg v a b, hP]
      rfl


/-! ## Single sites and the unmarked sites -/

theorem single_sizes {p : Part} (root : ι) (hdims : p.dims = [1, 0]) :
    ∀ k < p.dims.length,
      (({root} : Finset ι).filter ((fun _ => 0) · = k)).card = p.dims.getD k 0 := by
  intro k hk'
  rw [hdims] at hk' ⊢
  simp only [List.length_cons, List.length_nil] at hk'
  interval_cases k <;> simp [Finset.filter_singleton]

theorem single_covers {p : Part} (root : ι) (hdims : p.dims = [1, 0])
    (h0 : hasInd p [0, 0] 0 = true) (h1 : hasInd p [1, 0] 1 = true)
    (v : ι → Letter) : ∃ t < ntypes p, ∀ w : List ℕ, w.length = p.dims.length →
      localCount ⊥ {root} (fun _ => 0) p.dims.length v w = partCnt p w t := by
  have hprof : localProfile {root} (fun _ => 0) p.dims.length v =
      [if v root = 0 then 0 else 1, 0] := by
    rw [hdims]
    simp only [localProfile, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.nil_append, List.map_cons, List.map_nil, List.cons_append, wtOn]
    by_cases hv : v root = 0 <;> simp [Finset.filter_singleton, hv]
  by_cases hv : v root = 0
  · obtain ⟨t, ht, h⟩ := hasInd_spec h0
    refine ⟨t, ht, fun w _ => ?_⟩
    rw [localCount_bot, hprof, if_pos hv, h, ind]
    simp only [eq_comm]
  · obtain ⟨t, ht, h⟩ := hasInd_spec h1
    refine ⟨t, ht, fun w _ => ?_⟩
    rw [localCount_bot, hprof, if_neg hv, h, ind]
    simp only [eq_comm]

theorem rest_sizes {p : Part} (R : Finset ι) (hdims : p.dims = [R.card]) :
    ∀ k < p.dims.length, (R.filter ((fun _ => 0) · = k)).card = p.dims.getD k 0 := by
  intro k hk'
  rw [hdims] at hk' ⊢
  obtain rfl : k = 0 := by simpa using hk'
  simp

theorem rest_covers {p : Part} (R : Finset ι) (hdims : p.dims = [R.card])
    (hall : ∀ w < R.card + 1, hasInd p [w] w = true) (v : ι → Letter) :
    ∃ t < ntypes p, ∀ w : List ℕ, w.length = p.dims.length →
      localCount ⊥ R (fun _ => 0) p.dims.length v w = partCnt p w t := by
  have hlen : p.dims.length = 1 := by rw [hdims]; rfl
  obtain ⟨t, ht, h⟩ := hasInd_spec (hall (wtOn R v) (Nat.lt_succ_of_le (wtOn_le R v)))
  refine ⟨t, ht, fun w _ => ?_⟩
  rw [localCount_bot, hlen, localProfile_const_one, h, ind]
  simp only [eq_comm]

/-! ## Coefficient lists as polynomials -/

open Polynomial in
/-- A coefficient list as a polynomial. -/
noncomputable def toPoly : List ℕ → ℕ[X]
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * toPoly l

theorem coeff_toPoly : ∀ (l : List ℕ) (b : ℕ), (toPoly l).coeff b = l.getD b 0
  | [], b => by simp [toPoly]
  | a :: l, 0 => by simp [toPoly]
  | a :: l, b+1 => by
    simp [toPoly, Polynomial.coeff_X_mul, coeff_toPoly l b]

theorem toPoly_padd : ∀ p q : List ℕ, toPoly (padd p q) = toPoly p + toPoly q
  | [], q => by simp [padd, toPoly]
  | a :: p, [] => by simp [padd, toPoly]
  | a :: p, b :: q => by
    simp only [padd, toPoly, toPoly_padd p q, map_add]
    ring

theorem toPoly_map_mul (a : ℕ) : ∀ q : List ℕ, toPoly (q.map (a * ·)) = Polynomial.C a * toPoly q
  | [] => by simp [toPoly]
  | b :: q => by
    simp only [List.map_cons, toPoly, toPoly_map_mul a q, map_mul]
    ring

theorem toPoly_pmul : ∀ p q : List ℕ, toPoly (pmul p q) = toPoly p * toPoly q
  | [], q => by simp [pmul, toPoly]
  | a :: p, q => by
    rw [pmul, toPoly_padd, toPoly_map_mul]
    simp only [toPoly, toPoly_pmul p q, map_zero, zero_add]
    ring

theorem toPoly_prodList (n : ℕ) :
    ∀ Qs : List Profile, toPoly (prodList n Qs) = (Qs.map fun P => toPoly (polyOf n P)).prod
  | [] => by simp [prodList, toPoly]
  | P :: Qs => by
    have := toPoly_prodList n Qs
    simp only [prodList, List.map_cons, List.foldr_cons, List.prod_cons] at this ⊢
    rw [toPoly_pmul, this]

/-- Every list of elements of `L` is a permutation of one of the multisets. -/
theorem msets_complete {α : Type*} [DecidableEq α] :
    ∀ (L Ps : List α), (∀ P ∈ Ps, P ∈ L) → ∃ Qs ∈ msets L Ps.length, Qs.Perm Ps
  | [], Ps, h => by
    have : Ps = [] := List.eq_nil_iff_forall_not_mem.mpr fun P hP => by simpa using h P hP
    subst this
    exact ⟨[], by simp [msets], List.Perm.refl _⟩
  | a :: l, Ps, h => by
    have hP : List.Perm ((Ps.filter (· == a)) ++ Ps.filter (fun x => !(x == a))) Ps :=
      List.filter_append_perm _ _
    have hrep : Ps.filter (· == a) = List.replicate (Ps.count a) a := List.filter_beq a
    have h' : ∀ P ∈ Ps.filter (fun x => !(x == a)), P ∈ l := by
      intro P hP'
      rw [List.mem_filter] at hP'
      rcases List.mem_cons.mp (h P hP'.1) with rfl | hl
      · simp at hP'
      · exact hl
    obtain ⟨Qs', hQs', hperm⟩ := msets_complete l _ h'
    have hlen : Ps.length = Ps.count a + (Ps.filter (fun x => !(x == a))).length := by
      rw [← hP.length_eq, List.length_append, hrep, List.length_replicate]
    refine ⟨List.replicate (Ps.length - (Ps.filter (fun x => !(x == a))).length) a ++ Qs', ?_, ?_⟩
    · simp only [msets, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨_, by omega, Qs', hQs', rfl⟩
    · rw [show Ps.length - (Ps.filter (fun x => !(x == a))).length = Ps.count a by omega, ← hrep]
      exact (hperm.append_left _).trans hP

/-! ## Sums of subcodes with disjoint supports -/

/-- Words of the coset `v + U` with weight `b` on `S`. -/
noncomputable def cnt (S : Finset ι) (U : Code ι) (v : ι → Letter) (b : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun u => u ∈ U ∧ wtOn S (v + u) = b).card

theorem localCount_one (U : Code ι) (S : Finset ι) (v : ι → Letter) (b : ℕ) :
    localCount U S (fun _ => 0) 1 v [b] = cnt S U v b := by
  classical
  unfold localCount cnt
  refine congrArg Finset.card (Finset.ext fun u => ?_)
  simp only [Finset.mem_filter, localProfile_const_one, List.cons.injEq, and_true]

theorem cnt_eq_zero {S : Finset ι} {U : Code ι} {v : ι → Letter} {b : ℕ} (hb : S.card < b) :
    cnt S U v b = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - ⟨-, h⟩
  have := wtOn_le S (v + u)
  omega

theorem cnt_nil (v : ι → Letter) (b : ℕ) : cnt ∅ ⊥ v b = if b = 0 then 1 else 0 := by
  rw [← localCount_one, localCount_bot, localProfile_const_one]
  simp [wtOn, eq_comm]

theorem wtOn_union {S₁ S₂ : Finset ι} (h : Disjoint S₁ S₂) (z : ι → Letter) :
    wtOn (S₁ ∪ S₂) z = wtOn S₁ z + wtOn S₂ z := by
  unfold wtOn
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem wtOn_congr {S : Finset ι} {z z' : ι → Letter} (h : ∀ i ∈ S, z i = z' i) :
    wtOn S z = wtOn S z' := by
  unfold wtOn
  congr 1
  exact Finset.filter_congr fun i hi => by rw [h i hi]

/-- The weight counts of a sum of subcodes with disjoint supports are a convolution. -/
theorem cnt_sup {S₁ S₂ : Finset ι} {U₁ U₂ : Code ι} (hS : Disjoint S₁ S₂)
    (h₁ : ∀ x ∈ U₁, ∀ i ∉ S₁, x i = 0) (h₂ : ∀ x ∈ U₂, ∀ i ∉ S₂, x i = 0)
    (v : ι → Letter) (b : ℕ) :
    cnt (S₁ ∪ S₂) (U₁ ⊔ U₂) v b =
      ∑ x ∈ Finset.antidiagonal b, cnt S₁ U₁ v x.1 * cnt S₂ U₂ v x.2 := by
  classical
  have key : ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂,
      wtOn (S₁ ∪ S₂) (v + (u₁ + u₂)) = wtOn S₁ (v + u₁) + wtOn S₂ (v + u₂) := by
    intro u₁ hu₁ u₂ hu₂
    rw [wtOn_union hS]
    congr 1
    · refine wtOn_congr fun i hi => ?_
      simp [h₂ u₂ hu₂ i (Finset.disjoint_left.mp hS hi)]
    · refine wtOn_congr fun i hi => ?_
      simp [h₁ u₁ hu₁ i (Finset.disjoint_right.mp hS hi)]
  let A : ℕ → Finset (ι → Letter) := fun i =>
    Finset.univ.filter fun u => u ∈ U₁ ∧ wtOn S₁ (v + u) = i
  let B : ℕ → Finset (ι → Letter) := fun j =>
    Finset.univ.filter fun u => u ∈ U₂ ∧ wtOn S₂ (v + u) = j
  have hA : ∀ i, cnt S₁ U₁ v i = (A i).card := fun i => by
    unfold cnt
    refine congrArg Finset.card (Finset.ext fun u => ?_)
    simp only [A, Finset.mem_filter]
  have hB : ∀ j, cnt S₂ U₂ v j = (B j).card := fun j => by
    unfold cnt
    refine congrArg Finset.card (Finset.ext fun u => ?_)
    simp only [B, Finset.mem_filter]
  have hdisj : ((Finset.antidiagonal b : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      fun x => A x.1 ×ˢ B x.2 := by
    intro x hx y hy hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_product]
    left
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [A, Finset.mem_filter] at hu1 hu2
    apply hxy
    have hx' := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp hy)
    have h1 : x.1 = y.1 := hu1.2.2.symm.trans hu2.2.2
    ext <;> omega
  rw [Finset.sum_congr rfl fun x _ => by rw [hA, hB, ← Finset.card_product],
    ← Finset.card_biUnion hdisj]
  unfold cnt
  symm
  refine Finset.card_bij (fun q _ => q.1 + q.2) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_biUnion, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_antidiagonal] at hq ⊢
    obtain ⟨x, hx, ⟨hq1, hw1⟩, ⟨hq2, hw2⟩⟩ := hq
    exact ⟨Submodule.add_mem_sup hq1 hq2, by rw [key _ hq1 _ hq2, hw1, hw2, hx]⟩
  · intro q hq q' hq' h
    simp only [Finset.mem_biUnion, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq hq'
    obtain ⟨x, -, ⟨hq1, -⟩, ⟨hq2, -⟩⟩ := hq
    obtain ⟨x', -, ⟨hq1', -⟩, ⟨hq2', -⟩⟩ := hq'
    have e1 : q.1 = q'.1 := funext fun i => by
      by_cases hi : i ∈ S₁
      · have := congrFun h i
        simp only [Pi.add_apply] at this
        rwa [h₂ _ hq2 i (Finset.disjoint_left.mp hS hi), h₂ _ hq2' i (Finset.disjoint_left.mp hS hi),
          add_zero, add_zero] at this
      · rw [h₁ _ hq1 i hi, h₁ _ hq1' i hi]
    have e2 : q.2 = q'.2 := by
      have h' : q.1 + q.2 = q'.1 + q'.2 := h
      rw [e1] at h'
      exact add_left_cancel h'
    exact Prod.ext e1 e2
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hu.1
    refine ⟨(y, z), ?_, rfl⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_antidiagonal]
    exact ⟨(wtOn S₁ (v + y), wtOn S₂ (v + z)), by rw [← key y hy z hz]; exact hu.2,
      ⟨hy, rfl⟩, ⟨hz, rfl⟩⟩

/-! ## Several unmarked blocks -/

theorem foldr_supp {n : ℕ} (U : Code (Fin n)) : ∀ (es : List (Embed n ι)),
    ∀ x ∈ es.foldr (fun e U' => e.image U ⊔ U') ⊥,
      ∀ i ∉ es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅, x i = 0
  | [], x, hx, i, _ => by
    rw [List.foldr_nil, Submodule.mem_bot] at hx
    rw [hx]; rfl
  | e :: es, x, hx, i, hi => by
    rw [List.foldr_cons] at hx hi
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [Finset.mem_union, not_or] at hi
    rw [Pi.add_apply, e.image_supp U y hy i hi.1, foldr_supp U es z hz i hi.2, add_zero]

theorem disjoint_foldr {n : ℕ} (X : Finset ι) : ∀ (es : List (Embed n ι)),
    (∀ f ∈ es, Disjoint X (Finset.univ.image f.site)) →
      Disjoint X (es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅)
  | [], _ => by simp
  | e :: es, h => by
    rw [List.foldr_cons, Finset.disjoint_union_right]
    exact ⟨h e List.mem_cons_self, disjoint_foldr X es fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

theorem foldr_card {n : ℕ} : ∀ (es : List (Embed n ι)),
    es.Pairwise (fun e f => Disjoint (Finset.univ.image e.site) (Finset.univ.image f.site)) →
      (es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅).card = es.length * n
  | [], _ => by simp
  | e :: es, h => by
    rw [List.pairwise_cons] at h
    rw [List.foldr_cons, Finset.card_union_of_disjoint (disjoint_foldr _ es h.1), e.card_image,
      foldr_card es h.2, List.length_cons]
    ring

theorem foldr_le {D : Code ι} {n : ℕ} (U : Code (Fin n)) : ∀ es : List (Embed n ι),
    (∀ e ∈ es, e.image U ≤ D) → es.foldr (fun e U' => e.image U ⊔ U') ⊥ ≤ D
  | [], _ => bot_le
  | e :: es, h => sup_le (h e List.mem_cons_self)
      (foldr_le U es fun f hf => h f (List.mem_cons_of_mem _ hf))

/-- The weight counts of a coset of one unmarked block. -/
theorem block_cnt {D : Code ι} (hD : SelfDual D) {n : ℕ} (U : Code (Fin n)) (L : List Profile)
    (hL : ∀ v, Orth U v → ∃ P ∈ L, ∀ w : Fin 2 → ℕ,
      cosetCount U (markGroups n false) v w = P.get [w 0, w 1])
    (e : Embed n ι) (hle : e.image U ≤ D) {v : ι → Letter} (hv : v ∈ D) :
    ∃ P ∈ L, ∀ b, cnt (Finset.univ.image e.site) (e.image U) v b = (polyOf n P).getD b 0 := by
  obtain ⟨P, hPL, hP⟩ := hL _ (orth_pull hD e hle hv)
  refine ⟨P, hPL, fun b => ?_⟩
  by_cases hb : b ≤ n
  · rw [← localCount_one, localCount_block_false e U (fun _ => rfl) v b, hP, polyOf,
      getD_range_map _ _ (by omega)]
    rfl
  · rw [cnt_eq_zero (by rw [e.card_image]; omega), polyOf, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega)]
    rfl

/-- The weight counts of a coset of several unmarked blocks: a product of profiles. -/
theorem merged_count {D : Code ι} (hD : SelfDual D) {n : ℕ} (U : Code (Fin n)) (L : List Profile)
    (hL : ∀ v, Orth U v → ∃ P ∈ L, ∀ w : Fin 2 → ℕ,
      cosetCount U (markGroups n false) v w = P.get [w 0, w 1]) :
    ∀ (es : List (Embed n ι)), (∀ e ∈ es, e.image U ≤ D) →
      es.Pairwise (fun e f => Disjoint (Finset.univ.image e.site) (Finset.univ.image f.site)) →
      ∀ v ∈ D, ∃ Ps : List Profile, Ps.length = es.length ∧ (∀ P ∈ Ps, P ∈ L) ∧ ∀ b,
        cnt (es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅)
          (es.foldr (fun e U' => e.image U ⊔ U') ⊥) v b =
          ((Ps.map fun P => toPoly (polyOf n P)).prod).coeff b
  | [], _, _, v, _ => ⟨[], rfl, by simp, fun b => by simp [cnt_nil, Polynomial.coeff_one]⟩
  | e :: es, hle, hdisj, v, hv => by
    rw [List.pairwise_cons] at hdisj
    obtain ⟨P, hPL, hP⟩ := block_cnt hD U L hL e (hle e List.mem_cons_self) hv
    obtain ⟨Ps, hlen, hPs, hcnt⟩ := merged_count hD U L hL es
      (fun f hf => hle f (List.mem_cons_of_mem _ hf)) hdisj.2 v hv
    refine ⟨P :: Ps, by simp [hlen], ?_, fun b => ?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact hPL
      · exact hPs Q hQ
    · rw [List.foldr_cons, List.foldr_cons,
        cnt_sup (disjoint_foldr _ es hdisj.1) (e.image_supp U) (foldr_supp U es) v b,
        List.map_cons, List.prod_cons, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hP, hcnt, coeff_toPoly]

theorem mergedOK_spec {n : ℕ} {L : List Profile} {m : ℕ} {p : Part} (hp : mergedOK n L m p = true) :
    p.dims = [m * n] ∧ keysOK p = true ∧ ∀ q ∈ (msets L m).map (prodList n),
      ∃ ty < ntypes p, ∀ u ∈ positions p.dims, partCnt p u ty = q.getD (u.headD 0) 0 := by
  unfold mergedOK at hp
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hp.1.1, hp.1.2, fun q hq => hasAll_spec hp.2 _ (List.mem_map_of_mem hq)⟩

theorem merged_sizes {n : ℕ} (es : List (Embed n ι))
    (hdisj : es.Pairwise fun e f => Disjoint (Finset.univ.image e.site) (Finset.univ.image f.site))
    {p : Part} (hdims : p.dims = [es.length * n]) :
    ∀ k < p.dims.length, ((es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅).filter
      ((fun _ => 0) · = k)).card = p.dims.getD k 0 := by
  intro k hk'
  rw [hdims] at hk' ⊢
  obtain rfl : k = 0 := by simpa using hk'
  rw [List.getD_cons_zero, Finset.filter_true_of_mem (fun _ _ => rfl), foldr_card es hdisj]

theorem merged_covers {D : Code ι} (hD : SelfDual D) {n : ℕ} (U : Code (Fin n)) (L : List Profile)
    (hL : ∀ v, Orth U v → ∃ P ∈ L, ∀ w : Fin 2 → ℕ,
      cosetCount U (markGroups n false) v w = P.get [w 0, w 1])
    (es : List (Embed n ι)) (hle : ∀ e ∈ es, e.image U ≤ D)
    (hdisj : es.Pairwise fun e f => Disjoint (Finset.univ.image e.site) (Finset.univ.image f.site))
    (p : Part) (hp : mergedOK n L es.length p = true) :
    ∀ v ∈ D, ∃ t < ntypes p, ∀ w : List ℕ, w.length = p.dims.length →
      localCount (es.foldr (fun e U' => e.image U ⊔ U') ⊥)
        (es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅) (fun _ => 0) p.dims.length v w =
        partCnt p w t := by
  intro v hv
  obtain ⟨hdims, hk, hall⟩ := mergedOK_spec hp
  obtain ⟨Ps, hlen, hPs, hcnt⟩ := merged_count hD U L hL es hle hdisj v hv
  obtain ⟨Qs, hQs, hperm⟩ := msets_complete L Ps hPs
  rw [hlen] at hQs
  have hi := hall _ (List.mem_map.mpr ⟨Qs, hQs, rfl⟩)
  refine covers_of (merged_sizes es hdisj hdims) hk (fun w hw => ?_) hi
  have hlen' := length_of_mem_positions hw
  rw [hdims] at hlen' ⊢
  match w, hlen' with
  | [b], _ =>
    rw [List.length_singleton, localCount_one, hcnt, ← (hperm.map _).prod_eq,
      ← toPoly_prodList, coeff_toPoly]
    rfl

/-! ## Symmetries of the blocks -/

namespace Embed
variable {n : ℕ}

/-- `e` after a monomial map of the standard sites. -/
def comp (e : Embed n ι) (f : Embed n (Fin n)) : Embed n ι where
  site := e.site ∘ f.site
  inj := e.inj.comp f.inj
  scale j := e.scale (f.site j) * f.scale j
  scale_ne j := mul_ne_zero (e.scale_ne _) (f.scale_ne j)

theorem site_surj (f : Embed n (Fin n)) : Function.Surjective f.site :=
  Finite.injective_iff_surjective.mp f.inj

theorem comp_toLin (e : Embed n ι) (f : Embed n (Fin n)) (x : Fin n → Letter) :
    (e.comp f).toLin x = e.toLin (f.toLin x) := by
  funext m
  by_cases hm : ∃ i, e.site i = m
  · obtain ⟨i, rfl⟩ := hm
    obtain ⟨j, rfl⟩ := f.site_surj i
    have h1 : (e.comp f).toLin x (e.site (f.site j)) = (e.comp f).scale j * x j :=
      (e.comp f).toLin_site x j
    rw [h1, e.toLin_site, f.toLin_site]
    simp only [comp, mul_assoc]
  · simp only [not_exists] at hm
    rw [(e.comp f).toLin_off x (fun j => hm (f.site j)), e.toLin_off _ hm]

theorem comp_image (e : Embed n ι) (f : Embed n (Fin n)) (U : Code (Fin n)) :
    (e.comp f).image U = e.image (f.image U) := by
  unfold image
  rw [← Submodule.map_comp]
  congr 1
  exact LinearMap.ext (comp_toLin e f)

theorem comp_sites (e : Embed n ι) (f : Embed n (Fin n)) :
    Finset.univ.image (e.comp f).site = Finset.univ.image e.site := by
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨f.site j, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := f.site_surj i
    exact ⟨j, rfl⟩

theorem image_eq_of_le (f : Embed n (Fin n)) {U : Code (Fin n)} (h : f.image U ≤ U) :
    f.image U = U :=
  Submodule.eq_of_le_of_finrank_eq h (f.finrank_image U)

/-- A symmetry `f` of `U` moved into `e` keeps the image of `U` and the sites. -/
theorem sym (e : Embed n ι) (f : Embed n (Fin n)) {U : Code (Fin n)} (h : f.image U ≤ U) :
    (e.comp f).image U = e.image U ∧
      Finset.univ.image (e.comp f).site = Finset.univ.image e.site :=
  ⟨by rw [comp_image, image_eq_of_le f h], comp_sites e f⟩

theorem toLin_of_invol (f : Embed n (Fin n)) (h1 : ∀ i, f.scale i = 1)
    (hinv : ∀ i, f.site (f.site i) = i) (x : Fin n → Letter) : f.toLin x = x ∘ f.site :=
  f.toLin_eq_of x _ (fun i => by simp [h1, hinv]) (fun m hm => absurd (hinv m) (hm _))

end Embed
end

/-! ### `E₅` and `E₇` -/

/-- For each site `i`, a monomial symmetry of `E₅` sending site `0` to `i`. -/
def e5perm : Fin 5 → Fin 5 → Fin 5 :=
  ![![0,1,2,3,4], ![1,0,2,4,3], ![2,0,1,3,4], ![3,0,1,4,2], ![4,0,1,2,3]]

def e5scl : Fin 5 → Fin 5 → Fin 4 :=
  ![![1,1,1,1,1], ![1,2,3,3,3], ![1,1,1,1,3], ![1,2,3,1,3], ![1,3,2,1,3]]

theorem e5perm_inj : ∀ i, Function.Injective (e5perm i) := by decide

theorem e5scl_ne : ∀ i j, ofNat4 (e5scl i j) ≠ 0 := by decide

def e5sym (i : Fin 5) : Embed 5 (Fin 5) :=
  ⟨e5perm i, e5perm_inj i, fun j => ofNat4 (e5scl i j), e5scl_ne i⟩

theorem e5perm_zero : ∀ i, e5perm i 0 = i := by decide

theorem e5sym_mem : ∀ i b, (e5sym i).toLin (e5r b) ∈ list5 := by decide +kernel

theorem e5sym_le (i : Fin 5) : (e5sym i).image e5Code ≤ e5Code := by
  rw [e5Code_eq]
  exact (e5sym i).image_span_le fun b => by rw [← e5Code_eq, mem_list5]; exact e5sym_mem i b

/-- For each site `i`, a permutation symmetry of `E₇` sending site `0` to `i`. -/
def e7perm : Fin 7 → Fin 7 → Fin 7 :=
  ![![0,1,2,3,4,5,6], ![1,0,2,3,5,4,6], ![2,0,1,3,6,4,5], ![3,0,4,1,5,2,6],
    ![4,0,3,1,6,2,5], ![5,0,6,1,3,2,4], ![6,0,5,1,4,2,3]]

theorem e7perm_inj : ∀ i, Function.Injective (e7perm i) := by decide

def e7sym (i : Fin 7) : Embed 7 (Fin 7) := ⟨e7perm i, e7perm_inj i, fun _ => 1, fun _ => one_ne_zero⟩

theorem e7perm_zero : ∀ i, e7perm i 0 = i := by decide

theorem e7sym_mem : ∀ i b, (e7sym i).toLin (e7r b) ∈ list7 := by decide +kernel

theorem e7sym_le (i : Fin 7) : (e7sym i).image e7Code ≤ e7Code := by
  rw [e7Code_eq]
  exact (e7sym i).image_span_le fun b => by rw [← e7Code_eq, mem_list7]; exact e7sym_mem i b

/-! ### `D_{2k}`: swapping two pairs, and the two sites of pair `0` -/

def dSwapNat (p j : ℕ) : ℕ := if j / 2 = 0 then 2 * p + j % 2 else if j / 2 = p then j % 2 else j

theorem dSwapNat_lt {k p j : ℕ} (hp : p < k) (hj : j < 2 * k) : dSwapNat p j < 2 * k := by
  unfold dSwapNat; split_ifs <;> first | contradiction | omega

theorem dSwapNat_invol (p j : ℕ) : dSwapNat p (dSwapNat p j) = j := by
  unfold dSwapNat; split_ifs <;> first | contradiction | omega

def dSwap (k p : ℕ) (hp : p < k) : Embed (2*k) (Fin (2*k)) where
  site j := ⟨dSwapNat p j.val, dSwapNat_lt hp j.isLt⟩
  inj a b h := by
    have := congrArg (fun x : Fin (2*k) => dSwapNat p x.val) h
    simp only [dSwapNat_invol] at this
    exact Fin.ext this
  scale _ := 1
  scale_ne _ := one_ne_zero

theorem dSwap_val {k p : ℕ} (hp : p < k) (j : Fin (2*k)) :
    ((dSwap k p hp).site j).val = dSwapNat p j.val := rfl

theorem dSwap_fst {k p : ℕ} (hp : p < k) (q : Fin k) :
    (dSwap k p hp).site (fstSite q) = fstSite (Equiv.swap ⟨0, by omega⟩ ⟨p, hp⟩ q) := by
  apply Fin.ext
  show dSwapNat p (2 * q.val) = 2 * (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨p, hp⟩ q).val
  rw [Equiv.swap_apply_def]
  by_cases h1 : q.val = 0
  · rw [if_pos (Fin.ext h1)]; dsimp only; unfold dSwapNat; split_ifs <;> first | contradiction | omega
  · rw [if_neg (fun h => h1 (congrArg Fin.val h))]
    by_cases h2 : q.val = p
    · rw [if_pos (Fin.ext h2)]; dsimp only; unfold dSwapNat; split_ifs <;> first | contradiction | omega
    · rw [if_neg (fun h => h2 (congrArg Fin.val h))]; unfold dSwapNat; split_ifs <;> first | contradiction | omega

theorem dSwap_snd {k p : ℕ} (hp : p < k) (q : Fin k) :
    (dSwap k p hp).site (sndSite q) = sndSite (Equiv.swap ⟨0, by omega⟩ ⟨p, hp⟩ q) := by
  apply Fin.ext
  show dSwapNat p (2 * q.val + 1) = 2 * (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨p, hp⟩ q).val + 1
  rw [Equiv.swap_apply_def]
  by_cases h1 : q.val = 0
  · rw [if_pos (Fin.ext h1)]; dsimp only; unfold dSwapNat; split_ifs <;> first | contradiction | omega
  · rw [if_neg (fun h => h1 (congrArg Fin.val h))]
    by_cases h2 : q.val = p
    · rw [if_pos (Fin.ext h2)]; dsimp only; unfold dSwapNat; split_ifs <;> first | contradiction | omega
    · rw [if_neg (fun h => h2 (congrArg Fin.val h))]; unfold dSwapNat; split_ifs <;> first | contradiction | omega

theorem dSwap_le {k p : ℕ} (hp : p < k) : (dSwap k p hp).image (dCode k) ≤ dCode k := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨h1, h2⟩ := dCode_le hx
  rw [(dSwap k p hp).toLin_of_invol (fun _ => rfl) (fun i => Fin.ext (dSwapNat_invol p i.val))]
  apply mem_dCode_of
  · intro q
    simp only [Function.comp, dSwap_fst, dSwap_snd, h1]
  · simp only [Function.comp, dSwap_fst]
    rw [Equiv.sum_comp (Equiv.swap _ _) (fun q => x (fstSite q))]
    exact h2

def dFlipNat (j : ℕ) : ℕ := if j = 0 then 1 else if j = 1 then 0 else j

theorem dFlipNat_invol (j : ℕ) : dFlipNat (dFlipNat j) = j := by
  unfold dFlipNat; split_ifs <;> first | contradiction | omega

theorem dFlipNat_lt {k j : ℕ} (hk : 1 ≤ k) (hj : j < 2 * k) : dFlipNat j < 2 * k := by
  unfold dFlipNat; split_ifs <;> first | contradiction | omega

def dFlip (k : ℕ) (hk : 1 ≤ k) : Embed (2*k) (Fin (2*k)) where
  site j := ⟨dFlipNat j.val, dFlipNat_lt hk j.isLt⟩
  inj a b h := by
    have := congrArg (fun x : Fin (2*k) => dFlipNat x.val) h
    simp only [dFlipNat_invol] at this
    exact Fin.ext this
  scale _ := 1
  scale_ne _ := one_ne_zero

theorem dFlip_val {k : ℕ} (hk : 1 ≤ k) (j : Fin (2*k)) :
    ((dFlip k hk).site j).val = dFlipNat j.val := rfl

theorem dFlip_fst {k : ℕ} (hk : 1 ≤ k) (q : Fin k) :
    (dFlip k hk).site (fstSite q) = if q.val = 0 then sndSite q else fstSite q := by
  split_ifs with h
  · apply Fin.ext
    show dFlipNat (2 * q.val) = 2 * q.val + 1
    unfold dFlipNat; split_ifs <;> first | contradiction | omega
  · apply Fin.ext
    show dFlipNat (2 * q.val) = 2 * q.val
    unfold dFlipNat; split_ifs <;> first | contradiction | omega

theorem dFlip_snd {k : ℕ} (hk : 1 ≤ k) (q : Fin k) :
    (dFlip k hk).site (sndSite q) = if q.val = 0 then fstSite q else sndSite q := by
  split_ifs with h
  · apply Fin.ext
    show dFlipNat (2 * q.val + 1) = 2 * q.val
    unfold dFlipNat; split_ifs <;> first | contradiction | omega
  · apply Fin.ext
    show dFlipNat (2 * q.val + 1) = 2 * q.val + 1
    unfold dFlipNat; split_ifs <;> first | contradiction | omega

theorem dFlip_le {k : ℕ} (hk : 1 ≤ k) : (dFlip k hk).image (dCode k) ≤ dCode k := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨h1, h2⟩ := dCode_le hx
  rw [(dFlip k hk).toLin_of_invol (fun _ => rfl) (fun i => Fin.ext (dFlipNat_invol i.val))]
  apply mem_dCode_of
  · intro q
    simp only [Function.comp, dFlip_fst, dFlip_snd]
    split_ifs
    · exact (h1 q).symm
    · exact h1 q
  · rw [← h2]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Function.comp, dFlip_fst]
    split_ifs
    · exact (h1 q).symm
    · rfl

end Bound27
