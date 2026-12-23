import Bound27.PartsAux

/-!
# Local parts from blocks

Each kind of mark gives a `LocalPart`: its sites, its subcode and its groups,
and the promise that every coset of the subcode in `D` has one of the types
of the system's part. The promise comes from the coset profiles of
`Profiles.lean` and a finite comparison of those lists with the part's data,
which the kernel decides for each system (`…PartOK`).

Conventions, following `split_bounds.local` in the replay:
* a block marked as the root's block has groups `[1, size-1]`: the root
  (standard site 0) and the rest; any other block has one group `[size]`;
* `s1`, a root in no tetrad, has groups `[1, 0]`;
* the unmarked sites form one group `[n]` whose types are the weights `0..n`;
* `r`, `u`, `v` merge several unmarked `D₄`, `D₆` or `E₅` blocks into one group.

The comparisons (helpers in `PartsAux.lean`):
* a block or `w6`: every key of the part is a *position* (a local weight bounded by the
  group sizes), and for every profile `P` of the block some type has, at every position,
  the count of `P` (`hasAll`). The fast path (`rowsOK`) reads the part row by row: distinct
  keys, the row of key `k` starts with the profiles' counts at `k`, and the profiles vanish
  at the positions that are not keys; otherwise each profile is compared with every type.
  Coset counts vanish off the positions, and so do the part's counts, so the counts agree
  everywhere;
* `s1` and the unmarked sites: for each possible local weight `u` a type whose counts are
  `1` at `u` and `0` at every other key, `u` being a key exactly once (`hasInd`);
* merged blocks: the same as for a block, for the products of the weight coefficients of
  every multiset of `m` unmarked profiles (`msets`, in the order of Python's
  `combinations_with_replacement`; a coset of the sum of the blocks has the product of
  their profiles, in any order).
-/

namespace Bound27
open Theory.HermitianCode Check

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-- The coset profile lists of the standard blocks. -/
def blockProfiles : BlockType → Bool → List Profile
  | .d k, m => pairedProfiles k m
  | .e5, m => exceptionalProfiles5 m
  | .e7, m => exceptionalProfiles7 m

/-- Groups of a block's sites: the image of standard site 0 is group 0 when
`mark`, the other sites group 1; without `mark` every site is in group 0. -/
def blockGrp {n : ℕ} (e : Embed n ι) (mark : Bool) (i : ι) : ℕ :=
  if mark then (if ∃ j : Fin n, j.val = 0 ∧ e.site j = i then 0 else 1) else 0

/-- `t.Valid` as a Boolean. -/
def validB : BlockType → Bool
  | .d k => decide (2 ≤ k)
  | _ => true

/-- The part `p` has the groups of a block of type `t` and a type for every
coset profile of the block. Must be decidable quickly by the kernel.

`t.Valid`; `p.dims` is `[1, size-1]` (`mark`) or `[size]`; every key of `p` is a position;
every profile `P` of the block agrees at every position with some type (keys `[a, b]` of `P`,
read as `[b]` without `mark`). -/
def blockPartOK (t : BlockType) (mark : Bool) (p : Part) : Bool :=
  validB t && profilesOK t.size (blockProfiles t mark) mark p

/-- The same for the all-one word on six sites (`w6`). -/
def linePartOK (mark : Bool) (p : Part) : Bool := profilesOK 6 (lineProfiles 6 mark) mark p

/-- `s1`: groups `[1, 0]`; a type for the root being zero and one for it being nonzero
(counts `1` at `[0, 0]`, resp. `[1, 0]`, and `0` at every other key). -/
def singlePartOK (p : Part) : Bool :=
  p.dims == [1, 0] && hasInd p [0, 0] 0 && hasInd p [1, 0] 1

/-- The unmarked sites: groups `[n]`; the types include every weight `0..n` (for each `w` a
type with count `1` at `[w]` and `0` at every other key). -/
def restPartOK (n : ℕ) (p : Part) : Bool :=
  p.dims == [n] && (List.range (n+1)).all fun w => hasInd p [w] w

/-- `m` unmarked blocks of type `t` merged into one group `[m * size]`: every key of `p` is a
position, and for every multiset of `m` unmarked profiles of `t` the product of their weight
coefficients agrees at every position with some type. -/
def mergedPartOK (t : BlockType) (m : ℕ) (p : Part) : Bool :=
  mergedOK t.size (blockProfiles t false) m p

omit [Fintype ι] in
theorem blockGrp_site {n : ℕ} (e : Embed n ι) (mark : Bool) (i : Fin n) :
    blockGrp e mark (e.site i) = if mark then (if i.val = 0 then 0 else 1) else 0 := by
  unfold blockGrp
  cases mark
  · rfl
  · simp only [if_true]
    by_cases h : i.val = 0
    · rw [if_pos ⟨i, h, rfl⟩, if_pos h]
    · rw [if_neg, if_neg h]
      rintro ⟨j, hj, hji⟩
      exact h (e.inj hji ▸ hj)

theorem blockProfiles_spec (t : BlockType) (ht : t.Valid) (mark : Bool) (v : Fin t.size → Letter)
    (hv : Orth t.code v) : ∃ P ∈ blockProfiles t mark, ∀ w : Fin 2 → ℕ,
      cosetCount t.code (markGroups t.size mark) v w = P.get [w 0, w 1] := by
  cases t with
  | d k => exact d_profiles k ht mark v hv
  | e5 => exact e5_profiles mark v hv
  | e7 => exact e7_profiles mark v hv

theorem BlockType.size_pos (t : BlockType) (ht : t.Valid) : 0 < t.size := by
  cases t with
  | d k => have : 2 ≤ k := ht; show 0 < 2 * k; omega
  | e5 => show 0 < 5; omega
  | e7 => show 0 < 7; omega

theorem blockPartOK_prof {t : BlockType} {mark : Bool} {p : Part} (hp : blockPartOK t mark p = true) :
    profilesOK t.size (blockProfiles t mark) mark p = true :=
  ((Bool.and_eq_true _ _).mp hp).2

/-- A block of `D`, possibly the root's. -/
noncomputable def blockLocal (hD : SelfDual D) (t : BlockType) (ht : t.Valid) (e : Embed t.size ι)
    (hle : e.image t.code ≤ D) (mark : Bool) (p : Part) (hp : blockPartOK t mark p = true) :
    LocalPart D p where
  sites := Finset.univ.image e.site
  sub := e.image t.code
  grp := blockGrp e mark
  sub_le := hle
  supp := e.image_supp t.code
  grp_lt := block_grp_lt e mark (blockGrp_site e mark) (profilesOK_spec (blockPartOK_prof hp)).1
  sizes := block_sizes (t.size_pos ht) e mark (blockGrp_site e mark)
    (profilesOK_spec (blockPartOK_prof hp)).1
  covers := block_covers hD (t.size_pos ht) t.code (blockProfiles t mark) mark
    (blockProfiles_spec t ht mark) e hle (blockGrp_site e mark) p (blockPartOK_prof hp)

/-- A weight-six word of `D`, scaled to one on its sites (`w6`). -/
noncomputable def lineLocal (hD : SelfDual D) (e : Embed 6 ι) (hle : e.image (lineCode 6) ≤ D)
    (mark : Bool) (p : Part) (hp : linePartOK mark p = true) : LocalPart D p where
  sites := Finset.univ.image e.site
  sub := e.image (lineCode 6)
  grp := blockGrp e mark
  sub_le := hle
  supp := e.image_supp (lineCode 6)
  grp_lt := block_grp_lt e mark (blockGrp_site e mark) (profilesOK_spec hp).1
  sizes := block_sizes (by norm_num) e mark (blockGrp_site e mark) (profilesOK_spec hp).1
  covers := block_covers hD (by norm_num) (lineCode 6) (lineProfiles 6 mark) mark
    (line_profiles mark) e hle (blockGrp_site e mark) p hp

theorem singlePartOK_spec {p : Part} (hp : singlePartOK p = true) :
    p.dims = [1, 0] ∧ hasInd p [0, 0] 0 = true ∧ hasInd p [1, 0] 1 = true := by
  unfold singlePartOK at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

/-- The root alone (`s1`). -/
noncomputable def singleLocal (root : ι) (p : Part) (hp : singlePartOK p = true) : LocalPart D p where
  sites := {root}
  sub := ⊥
  grp := fun _ => 0
  sub_le := bot_le
  supp := fun x hx _ _ => by rw [Submodule.mem_bot] at hx; rw [hx]; rfl
  grp_lt := fun _ _ => by rw [(singlePartOK_spec hp).1]; simp
  sizes := single_sizes root (singlePartOK_spec hp).1
  covers := fun v _ => single_covers root (singlePartOK_spec hp).1 (singlePartOK_spec hp).2.1
    (singlePartOK_spec hp).2.2 v

theorem restPartOK_spec {n : ℕ} {p : Part} (hp : restPartOK n p = true) :
    p.dims = [n] ∧ ∀ w < n + 1, hasInd p [w] w = true := by
  unfold restPartOK at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hp
  exact ⟨hp.1, hp.2⟩

/-- The unmarked sites. -/
noncomputable def restLocal (R : Finset ι) (p : Part) (hp : restPartOK R.card p = true) : LocalPart D p where
  sites := R
  sub := ⊥
  grp := fun _ => 0
  sub_le := bot_le
  supp := fun x hx _ _ => by rw [Submodule.mem_bot] at hx; rw [hx]; rfl
  grp_lt := fun _ _ => by rw [(restPartOK_spec hp).1]; simp
  sizes := rest_sizes R (restPartOK_spec hp).1
  covers := fun v _ => rest_covers R (restPartOK_spec hp).1 (restPartOK_spec hp).2 v

/-- Several unmarked blocks of the same type with disjoint sites, merged. -/
noncomputable def mergedLocal (hD : SelfDual D) (t : BlockType) (ht : t.Valid) (es : List (Embed t.size ι))
    (hle : ∀ e ∈ es, e.image t.code ≤ D)
    (hdisj : es.Pairwise fun e f => Disjoint (Finset.univ.image e.site) (Finset.univ.image f.site))
    (p : Part) (hp : mergedPartOK t es.length p = true) : LocalPart D p where
  sites := es.foldr (fun e S => Finset.univ.image e.site ∪ S) ∅
  sub := es.foldr (fun e U => e.image t.code ⊔ U) ⊥
  grp := fun _ => 0
  sub_le := by exact foldr_le t.code es hle
  supp := by exact foldr_supp t.code es
  grp_lt := fun _ _ => by rw [(mergedOK_spec hp).1]; simp
  sizes := by exact merged_sizes es hdisj (mergedOK_spec hp).1
  covers := by
    exact merged_covers hD t.code (blockProfiles t false) (blockProfiles_spec t ht false) es hle
      hdisj p hp

/-- Any site of a block can be made standard site 0 by a symmetry of the block. -/
theorem rootEmbed (t : BlockType) (ht : t.Valid) (e : Embed t.size ι) (i : Fin t.size) :
    ∃ e' : Embed t.size ι, e'.image t.code = e.image t.code ∧
      Finset.univ.image e'.site = Finset.univ.image e.site ∧
      ∃ j : Fin t.size, j.val = 0 ∧ e'.site j = e.site i := by
  cases t with
  | d k =>
    have hk : 2 ≤ k := ht
    revert e i
    show ∀ (e : Embed (2*k) ι) (i : Fin (2*k)), ∃ e' : Embed (2*k) ι,
      e'.image (dCode k) = e.image (dCode k) ∧
      Finset.univ.image e'.site = Finset.univ.image e.site ∧
      ∃ j : Fin (2*k), j.val = 0 ∧ e'.site j = e.site i
    intro e i
    have hi : i.val < 2 * k := i.isLt
    have hp : i.val / 2 < k := by omega
    obtain ⟨h1, h2⟩ := e.sym (dSwap k (i.val / 2) hp) (dSwap_le hp)
    by_cases hr : i.val % 2 = 0
    · refine ⟨e.comp (dSwap k (i.val / 2) hp), h1, h2, ⟨0, by omega⟩, rfl, ?_⟩
      show e.site _ = e.site i
      congr 1
      apply Fin.ext
      rw [dSwap_val]
      simp only [dSwapNat, Nat.zero_div, Nat.zero_mod, if_true]
      omega
    · obtain ⟨h3, h4⟩ := (e.comp (dSwap k (i.val / 2) hp)).sym (dFlip k (by omega)) (dFlip_le _)
      refine ⟨(e.comp (dSwap k (i.val / 2) hp)).comp (dFlip k (by omega)), h3.trans h1, h4.trans h2,
        ⟨0, by omega⟩, rfl, ?_⟩
      show e.site _ = e.site i
      congr 1
      apply Fin.ext
      rw [dSwap_val, dFlip_val]
      simp only [dSwapNat, dFlipNat, if_true]
      omega
  | e5 =>
    revert e i
    show ∀ (e : Embed 5 ι) (i : Fin 5), ∃ e' : Embed 5 ι, e'.image e5Code = e.image e5Code ∧
      Finset.univ.image e'.site = Finset.univ.image e.site ∧
      ∃ j : Fin 5, j.val = 0 ∧ e'.site j = e.site i
    intro e i
    obtain ⟨h1, h2⟩ := e.sym (e5sym i) (e5sym_le i)
    exact ⟨e.comp (e5sym i), h1, h2, 0, rfl, by
      show e.site (e5perm i 0) = e.site i
      rw [e5perm_zero]⟩
  | e7 =>
    revert e i
    show ∀ (e : Embed 7 ι) (i : Fin 7), ∃ e' : Embed 7 ι, e'.image e7Code = e.image e7Code ∧
      Finset.univ.image e'.site = Finset.univ.image e.site ∧
      ∃ j : Fin 7, j.val = 0 ∧ e'.site j = e.site i
    intro e i
    obtain ⟨h1, h2⟩ := e.sym (e7sym i) (e7sym_le i)
    exact ⟨e.comp (e7sym i), h1, h2, 0, rfl, by
      show e.site (e7perm i 0) = e.site i
      rw [e7perm_zero]⟩

end Bound27
