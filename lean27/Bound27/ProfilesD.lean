import Bound27.ProfilesLemmas

/-!
# Coset profiles of `D_{2k}`

The dual of `D_{2k}` consists of the words whose two entries on every pair have
a common sum `d`. A coset of `D_{2k}` in its dual is determined by `d` and by
the sum `h` of the first entries of the pairs, and its words are parametrized
by the first entries `x` (with `Σ x = h`); the second entries are `x + d`.
Counting first entries by their sum and weight is the dynamic program
`pairTable`. Scaling by a nonzero letter reduces `d` to `0` or `1`.
-/

namespace Bound27
open Theory.HermitianCode Finset

/-! ## Counting first entries -/

/-- Weight of the pair `(x, x + d)`. -/
def pwL (d x : Letter) : ℕ := (if x = 0 then 0 else 1) + (if x + d = 0 then 0 else 1)

/-- Root weight of a pair word whose root entry is `x`. -/
def rh (mark : Bool) (x : Letter) : ℕ := if mark ∧ x ≠ 0 then 1 else 0

theorem rh_le_one (mark : Bool) (x : Letter) : rh mark x ≤ 1 := by
  unfold rh; split_ifs <;> omega

theorem pw_letterOf {d x : ℕ} (hd : d < 4) (hx : x < 4) :
    pwL (letterOf d) (letterOf x) = pairWt d x := by
  interval_cases d <;> interval_cases x <;> decide

theorem rh_letterOf (mark : Bool) {x : ℕ} (hx : x < 4) :
    rh mark (letterOf x) = rootHit mark x := by
  interval_cases x <;> cases mark <;> decide

theorem rootHit_le_pairWt (mark : Bool) (d x : ℕ) : rootHit mark x ≤ pairWt d x := by
  unfold rootHit pairWt; split_ifs <;> simp_all

theorem card_cons {m : ℕ} (P : Letter → (Fin m → Letter) → Prop) [∀ a y, Decidable (P a y)] :
    (univ.filter fun x : Fin (m+1) → Letter => P (x 0) (Fin.tail x)).card =
      ∑ a, (univ.filter fun y : Fin m → Letter => P a y).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (m+1) => Letter).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

/-- First entries of `m` pairs with sum `s` and total pair weight `t`. -/
def pairCount (d : Letter) (m : ℕ) (s : Letter) (t : ℕ) : ℕ :=
  (univ.filter fun x : Fin m → Letter => ∑ p, x p = s ∧ ∑ p, pwL d (x p) = t).card

theorem pairCount_zero (d s : Letter) (t : ℕ) :
    pairCount d 0 s t = if s = 0 ∧ t = 0 then 1 else 0 := by
  unfold pairCount
  rw [Finset.card_filter, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs, ht, eq_comm]

theorem pairCount_succ (d : Letter) (m : ℕ) (s : Letter) (t : ℕ) :
    pairCount d (m+1) s t =
      ∑ a, if pwL d a ≤ t then pairCount d m (s - a) (t - pwL d a) else 0 := by
  unfold pairCount
  rw [Finset.filter_congr (q := fun x : Fin (m+1) → Letter =>
      x 0 + ∑ p, Fin.tail x p = s ∧ pwL d (x 0) + ∑ p, pwL d (Fin.tail x p) = t)
      (fun x _ => by simp only [Fin.sum_univ_succ, Fin.tail]),
    card_cons (fun a y => a + ∑ p, y p = s ∧ pwL d a + ∑ p, pwL d (y p) = t)]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← h1]; abel, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1]; abel, by omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y - ⟨-, h2⟩
    omega

theorem pairTable_spec {d : ℕ} (hd : d < 4) (m : ℕ) {s : ℕ} (hs : s < 4) (t : ℕ) :
    ((pairTable d m).getD s []).getD t 0 = pairCount (letterOf d) m (letterOf s) t := by
  induction m generalizing s t with
  | zero =>
    rw [pairCount_zero]
    simp only [letterOf_eq_zero hs]
    interval_cases s <;> cases t <;> simp [pairTable]
  | succ m ih =>
    rw [pairTable, pairStep, getD_range_map _ _ hs, getD_sumPolys, pairCount_succ, sum_letters,
      List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hx : x < 4 := List.mem_range.mp hx
    simp only [Function.comp, getD_shiftBy]
    rw [pw_letterOf hd hx, letterOf_sub hs hx, ih (xor_lt_four hs hx)]

theorem rootPoly_spec (mark : Bool) {d u : ℕ} (hd : d < 4) (hu : u < 4) (m a b : ℕ) :
    (rootPoly mark d u a (pairTable d m)).getD b 0 =
      (univ.filter fun x : Fin (m+1) → Letter => ∑ p, x p = letterOf u ∧ rh mark (x 0) = a ∧
        ∑ p, pwL (letterOf d) (x p) = a + b).card := by
  rw [rootPoly, getD_sumPolys, List.map_map,
    Finset.filter_congr (q := fun x : Fin (m+1) → Letter =>
      x 0 + ∑ p, Fin.tail x p = letterOf u ∧ rh mark (x 0) = a ∧
        pwL (letterOf d) (x 0) + ∑ p, pwL (letterOf d) (Fin.tail x p) = a + b)
      (fun x _ => by simp only [Fin.sum_univ_succ, Fin.tail]),
    card_cons (fun c y => c + ∑ p, y p = letterOf u ∧ rh mark c = a ∧
      pwL (letterOf d) c + ∑ p, pwL (letterOf d) (y p) = a + b), sum_letters]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have hx : x < 4 := List.mem_range.mp hx
  simp only [Function.comp, rh_letterOf mark hx, pw_letterOf hd hx]
  by_cases ha : rootHit mark x = a
  · have hge := rootHit_le_pairWt mark d x
    rw [if_pos ha, getD_shiftBy]
    split_ifs with hb
    · rw [pairTable_spec hd m (xor_lt_four hu hx)]
      unfold pairCount
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        refine ⟨?_, ha, by omega⟩
        rw [hy.1, ← letterOf_sub hu hx]; abel
      · intro hy
        refine ⟨?_, by omega⟩
        rw [← letterOf_sub hu hx, ← hy.1]; abel
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      have := hy.2.2
      omega
  · rw [if_neg ha, List.getD_nil]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    exact ha hy.2.1

/-! ## The code `D_{2k}` -/

section
variable {k : ℕ}

/-- The first site `2p` of pair `p`. -/
def fstSite (p : Fin k) : Fin (2*k) := ⟨2 * p.val, by omega⟩

/-- The second site `2p + 1` of pair `p`. -/
def sndSite (p : Fin k) : Fin (2*k) := ⟨2 * p.val + 1, by omega⟩

/-- Sites of `Fin (2k)` as pairs. -/
def pairEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2*k) where
  toFun q := ⟨2 * q.1.val + q.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv q := by
    ext
    · simp only; omega
    · simp only; omega
  right_inv i := by
    ext; simp only; omega

theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : Fin (2*k) → M) :
    ∑ i, f i = ∑ p : Fin k, (f (fstSite p) + f (sndSite p)) := by
  rw [← (pairEquiv k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_two]
  rfl

theorem dRow_fst (j : ℕ) (p : Fin k) :
    dRow k j (fstSite p) = if p.val = 0 ∨ p.val = j then 1 else 0 := by
  unfold dRow fstSite
  simp only [show 2 * p.val / 2 = p.val by omega]

theorem dRow_snd (j : ℕ) (p : Fin k) :
    dRow k j (sndSite p) = if p.val = 0 ∨ p.val = j then 1 else 0 := by
  unfold dRow sndSite
  simp only [show (2 * p.val + 1) / 2 = p.val by omega]

/-- The linear conditions satisfied by `D_{2k}`. -/
def dCond (k : ℕ) : Code (Fin (2*k)) where
  carrier := {u | (∀ p, u (fstSite p) = u (sndSite p)) ∧ ∑ p, u (fstSite p) = 0}
  add_mem' := by
    rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    refine ⟨fun p => by simp [hu1 p, hv1 p], ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hu2, hv2, add_zero]
  zero_mem' := ⟨fun _ => rfl, by simp⟩
  smul_mem' := by
    rintro c u ⟨hu1, hu2⟩
    refine ⟨fun p => by simp [hu1 p], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu2, mul_zero]

theorem dRow_mem_icc {j : ℕ} (hj : j ∈ Finset.Icc 1 (k-1)) : dRow k j ∈ dCode k :=
  Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj))

theorem dCode_le : dCode k ≤ dCond k := by
  refine Submodule.span_le.mpr ?_
  intro x hx
  rw [Finset.mem_coe, Finset.mem_image] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [Finset.mem_Icc] at hj
  refine ⟨fun p => by rw [dRow_fst, dRow_snd], ?_⟩
  simp only [dRow_fst]
  rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin k) ⟨j, by omega⟩]
  · simp only [true_or, if_true, or_true]
    exact twice 1
  · intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
  · intro c _ hc
    rw [if_neg]
    rintro (h | h)
    · exact hc.1 (Fin.ext h)
    · exact hc.2 (Fin.ext h)
  · simp
  · simp

theorem mem_dCode_of (u : Fin (2*k) → Letter) (h1 : ∀ p, u (fstSite p) = u (sndSite p))
    (h2 : ∑ p, u (fstSite p) = 0) : u ∈ dCode k := by
  set c : ℕ → Letter := fun j => if h : j < k then u (fstSite ⟨j, h⟩) else 0 with hc
  have hu : ∀ i : Fin (2*k), u i = c (i.val / 2) := by
    intro i
    have hq : i.val / 2 < k := by omega
    simp only [hc, dif_pos hq]
    rcases Nat.even_or_odd' i.val with ⟨q, hq' | hq'⟩
    · congr 1; ext; simp only [fstSite]; omega
    · rw [h1]; congr 1; ext; simp only [sndSite]; omega
  have hsum : u = ∑ j ∈ Finset.Icc 1 (k-1), c j • dRow k j := by
    funext i
    rw [Finset.sum_apply, hu i]
    simp only [Pi.smul_apply, smul_eq_mul, dRow]
    by_cases h0 : i.val / 2 = 0
    · simp only [h0, true_or, if_true, mul_one]
      have hk : 0 < k := by omega
      have hr : Finset.range k = insert 0 (Finset.Icc 1 (k-1)) := by
        ext j; simp; omega
      have h2' : ∑ j ∈ Finset.range k, c j = 0 := by
        rw [← h2, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [hc, p.isLt]
      rw [hr, Finset.sum_insert (by simp)] at h2'
      exact eq_of_add_eq_zero' h2'
    · simp only [h0, false_or, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      rw [if_pos (by rw [Finset.mem_Icc]; omega)]
  rw [hsum]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (dRow_mem_icc hj)

theorem pair_sum_of_orth {v : Fin (2*k) → Letter} (hv : Orth (dCode k) v) (h0 : 0 < k)
    (p : Fin k) :
    v (sndSite p) = v (fstSite p) + (v (fstSite ⟨0, h0⟩) + v (sndSite ⟨0, h0⟩)) := by
  by_cases hp : p.val = 0
  · have : p = ⟨0, h0⟩ := Fin.ext hp
    subst this
    rw [← add_assoc, twice, zero_add]
  · have hj : p.val ∈ Finset.Icc 1 (k-1) := by rw [Finset.mem_Icc]; omega
    have h := hv _ (dRow_mem_icc hj)
    unfold Theory.HermitianCode.inner at h
    rw [sum_pairs] at h
    simp only [dRow_fst, dRow_snd] at h
    rw [Finset.sum_eq_add (⟨0, h0⟩ : Fin k) p] at h
    · simp only [true_or, if_true, or_true, one_pow, one_mul] at h
      apply eq_of_add_eq_zero'
      rw [← h]; abel
    · intro h'; exact hp (by rw [← h'])
    · intro c _ hc
      have : ¬ (c.val = 0 ∨ c.val = p.val) := by
        rintro (h | h)
        · exact hc.1 (Fin.ext h)
        · exact hc.2 (Fin.ext h)
      simp [this]
    · simp
    · simp

/-! ## Words of a coset -/

/-- The word with first entries `x` and pair sum `d`. -/
def cosetPairWord (k : ℕ) (d : Letter) (x : Fin k → Letter) : Fin (2*k) → Letter :=
  fun i => x ⟨i.val / 2, by omega⟩ + if i.val % 2 = 0 then 0 else d

theorem pairWord_fst (d : Letter) (x : Fin k → Letter) (p : Fin k) :
    cosetPairWord k d x (fstSite p) = x p := by
  unfold cosetPairWord fstSite
  simp only [show 2 * p.val % 2 = 0 by omega, if_true, add_zero]
  congr 1; ext; simp only; omega

theorem pairWord_snd (d : Letter) (x : Fin k → Letter) (p : Fin k) :
    cosetPairWord k d x (sndSite p) = x p + d := by
  unfold cosetPairWord sndSite
  simp only [show (2 * p.val + 1) % 2 = 1 by omega, one_ne_zero, if_false]
  congr 2; ext; simp only; omega

theorem pairWord_wt (d : Letter) (x : Fin k → Letter) :
    (univ.filter fun i => cosetPairWord k d x i ≠ 0).card = ∑ p, pwL d (x p) := by
  rw [Finset.card_filter, sum_pairs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pairWord_fst, pairWord_snd]
  unfold pwL
  split_ifs <;> simp_all

/-- Words of `v + D_{2k}` are the pair words with first entries summing to `Σ v(2p)`. -/
theorem dCount (m : ℕ) (mark : Bool) (v : Fin (2*(m+1)) → Letter)
    (hv : Orth (dCode (m+1)) v) (w : Fin 2 → ℕ) :
    cosetCount (dCode (m+1)) (markGroups (2*(m+1)) mark) v w =
      (univ.filter fun x : Fin (m+1) → Letter => ∑ p, x p = ∑ p, v (fstSite p) ∧
        rh mark (x 0) = w 0 ∧
        ∑ p, pwL (v (fstSite 0) + v (sndSite 0)) (x p) = w 0 + w 1).card := by
  set d := v (fstSite 0) + v (sndSite 0) with hd
  have hpair : ∀ p, v (sndSite p) = v (fstSite p) + d := fun p =>
    pair_sum_of_orth hv (Nat.succ_pos m) p
  have hpos : 0 < 2 * (m+1) := by omega
  -- the split weight of a pair word
  have hprof : ∀ x : Fin (m+1) → Letter,
      profile (markGroups (2*(m+1)) mark) (cosetPairWord (m+1) d x) = w ↔
        rh mark (x 0) = w 0 ∧ ∑ p, pwL d (x p) = w 0 + w 1 := by
    intro x
    have h0 : profile (markGroups (2*(m+1)) mark) (cosetPairWord (m+1) d x) 0 = rh mark (x 0) := by
      rw [profile_markGroups_zero _ _ hpos]
      have : cosetPairWord (m+1) d x ⟨0, hpos⟩ = x 0 := pairWord_fst d x 0
      rw [this]; rfl
    have h1 := profile_markGroups_add mark (cosetPairWord (m+1) d x)
    rw [pairWord_wt, h0] at h1
    constructor
    · rintro rfl
      exact ⟨h0.symm, by omega⟩
    · rintro ⟨ha, hb⟩
      funext i
      fin_cases i
      · simpa [h0] using ha.symm ▸ rfl
      · simp only [Fin.mk_one]; omega
  have hmemD : ∀ x : Fin (m+1) → Letter, ∑ p, x p = ∑ p, v (fstSite p) →
      cosetPairWord (m+1) d x - v ∈ dCode (m+1) := by
    intro x hx
    apply mem_dCode_of
    · intro p
      simp only [Pi.sub_apply, pairWord_fst, pairWord_snd, hpair p]
      abel
    · simp only [Pi.sub_apply, pairWord_fst, Finset.sum_sub_distrib, hx, sub_self]
  have hword : ∀ u : Fin (2*(m+1)) → Letter, u ∈ dCode (m+1) →
      cosetPairWord (m+1) d (fun p => v (fstSite p) + u (fstSite p)) = v + u := by
    intro u hu
    have hu' := dCode_le hu
    funext i
    have hq : i.val / 2 < m + 1 := by omega
    rcases Nat.even_or_odd' i.val with ⟨q, hq' | hq'⟩
    · have : i = fstSite ⟨q, by omega⟩ := by ext; simp only [fstSite]; omega
      rw [this, pairWord_fst]; rfl
    · have : i = sndSite ⟨q, by omega⟩ := by ext; simp only [sndSite]; omega
      rw [this, pairWord_snd, Pi.add_apply, hpair, ← hu'.1]
      abel
  unfold cosetCount
  refine Finset.card_bij' (fun u _ => fun p => v (fstSite p) + u.val (fstSite p))
    (fun x hx => ⟨cosetPairWord (m+1) d x - v, hmemD x (Finset.mem_filter.mp hx).2.1⟩) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [← hword u.val u.2, hprof] at hu
    refine ⟨?_, hu⟩
    rw [Finset.sum_add_distrib, (dCode_le u.2).2, add_zero]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [add_sub_cancel, hprof]
    exact hx.2
  · intro u _
    ext1
    simp only
    rw [hword u.val u.2, add_sub_cancel_left]
  · intro x _
    funext p
    simp only [Pi.sub_apply, pairWord_fst]
    abel

end

/-! ## The profiles -/

theorem pairedProfile_get (m : ℕ) (mark : Bool) (d u a b : ℕ) :
    (pairedProfile (m+1) mark d u).get [a, b] =
      (if a = 0 then (rootPoly mark d u 0 (pairTable d m)).getD b 0 else 0) +
        (if a = 1 then (rootPoly mark d u 1 (pairTable d m)).getD b 0 else 0) := by
  simp [pairedProfile, Profile.get_append, get_profOf]

theorem mem_pairedProfiles {k : ℕ} {mark : Bool} {d u : ℕ} (hd : d = 0 ∨ d = 1) (hu : u < 4) :
    pairedProfile k mark d u ∈ pairedProfiles k mark := by
  apply mem_dedupFirst
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]
  exact ⟨d, hd, u, hu, rfl⟩

/-- The case of pair sum `0` or `1`. -/
theorem d_profiles_aux (m : ℕ) (mark : Bool) (v : Fin (2*(m+1)) → Letter)
    (hv : Orth (dCode (m+1)) v) {dc : ℕ} (hdc : dc = 0 ∨ dc = 1)
    (hd : v (fstSite 0) + v (sndSite 0) = letterOf dc) :
    ∃ P ∈ pairedProfiles (m+1) mark, ∀ w : Fin 2 → ℕ,
      cosetCount (dCode (m+1)) (markGroups (2*(m+1)) mark) v w = P.get [w 0, w 1] := by
  obtain ⟨uc, huc, hu⟩ := exists_letterOf (∑ p, v (fstSite p))
  have hdc4 : dc < 4 := by omega
  refine ⟨pairedProfile (m+1) mark dc uc, mem_pairedProfiles hdc huc, fun w => ?_⟩
  rw [dCount m mark v hv w, hd, ← hu, pairedProfile_get]
  obtain h | h | h : w 0 = 0 ∨ w 0 = 1 ∨ 2 ≤ w 0 := by omega
  · rw [h, if_pos rfl, if_neg zero_ne_one, add_zero, rootPoly_spec mark hdc4 huc]
  · rw [h, if_neg one_ne_zero, if_pos rfl, zero_add, rootPoly_spec mark hdc4 huc]
  · rw [if_neg (by omega), if_neg (by omega), add_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro x - ⟨-, h2, -⟩
    have := rh_le_one mark (x 0)
    omega

theorem d_profiles (k : ℕ) (hk : 2 ≤ k) (mark : Bool) (v : Fin (2*k) → Letter)
    (hv : Orth (dCode k) v) :
    ∃ P ∈ pairedProfiles k mark, ∀ w : Fin 2 → ℕ,
      cosetCount (dCode k) (markGroups (2*k) mark) v w = P.get [w 0, w 1] := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  by_cases h0 : v (fstSite 0) + v (sndSite 0) = 0
  · exact d_profiles_aux m mark v hv (Or.inl rfl) (by rw [h0]; rfl)
  · set c := (v (fstSite 0) + v (sndSite 0))⁻¹ with hc
    have hc0 : c ≠ 0 := inv_ne_zero h0
    obtain ⟨P, hP, hPw⟩ := d_profiles_aux m mark (c • v) (hv.smul c) (Or.inr rfl)
      (by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hc, inv_mul_cancel₀ h0]; rfl)
    exact ⟨P, hP, fun w => by rw [← hPw w, cosetCount_smul _ _ _ _ hc0]⟩

end Bound27
