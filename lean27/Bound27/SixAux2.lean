import Bound27.SixAux1

/-!
# Least words of the cosets of `D_{2k}`, `k ≥ 4`, of weight at most five

A word orthogonal to `D_{2k}` has constant pair sums `d` (`sx_orth_pairWord`): its pairs
are `(z_p, z_p + d)`.

* `d = 0`: least weight in the coset leaves a single nonzero pair (two nonzero pairs `p`,
  `q` are reduced by `z_q` on both), the vector `(1, 1, 0, …)` after a pair swap and a
  scale.
* `d ≠ 0`: a pair has weight one when `z_p ∈ {0, d}` and two otherwise, so the weight is
  `k` plus the number of such bad pairs; with `k ≥ 4` and weight at most five there is at
  most one, and the word is `(0, 1, 0, 1, …)` or `(ω, ω², 0, 1, …)` after a pair swap,
  flips inside pairs and the scale `d`.

The monomial maps used are `sxDE τ ε a`: pair `q` goes to pair `τ q`, flipped when `ε q`,
everything scaled by `a`; they are symmetries of `D_{2k}` (`sxDE_le`).
-/

namespace Bound27
open Theory.HermitianCode

section
variable {k : ℕ}

theorem sx_half_lt (j : Fin (2*k)) : j.val / 2 < k := by have := j.isLt; omega

/-- The low bit of the image of `2q + i`: `i xor ε`. -/
def sxBit (ε : Bool) (i : ℕ) : ℕ := (i + if ε then 1 else 0) % 2

theorem sxBit_lt (ε : Bool) (i : ℕ) : sxBit ε i < 2 := Nat.mod_lt _ (by norm_num)

/-- Standard site `2q + i` goes to `2 τ(q) + (i xor ε q)`. -/
def sxDSite (τ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (j : Fin (2*k)) : Fin (2*k) :=
  ⟨2 * (τ ⟨j.val / 2, sx_half_lt j⟩).val + sxBit (ε ⟨j.val / 2, sx_half_lt j⟩) (j.val % 2), by
    have := (τ ⟨j.val / 2, sx_half_lt j⟩).isLt
    have := sxBit_lt (ε ⟨j.val / 2, sx_half_lt j⟩) (j.val % 2)
    omega⟩

theorem sxDSite_val (τ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (j : Fin (2*k)) (q : Fin k)
    (hq : j.val / 2 = q.val) : (sxDSite τ ε j).val = 2 * (τ q).val + sxBit (ε q) (j.val % 2) := by
  have : (⟨j.val / 2, sx_half_lt j⟩ : Fin k) = q := Fin.ext hq
  simp only [sxDSite, this]

theorem sxDSite_inj (τ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
    Function.Injective (sxDSite τ ε) := by
  intro a b h
  have h' := congrArg Fin.val h
  rw [sxDSite_val τ ε a ⟨a.val / 2, sx_half_lt a⟩ rfl,
    sxDSite_val τ ε b ⟨b.val / 2, sx_half_lt b⟩ rfl] at h'
  have ba := sxBit_lt (ε ⟨a.val / 2, sx_half_lt a⟩) (a.val % 2)
  have bb := sxBit_lt (ε ⟨b.val / 2, sx_half_lt b⟩) (b.val % 2)
  have hq : τ ⟨a.val / 2, sx_half_lt a⟩ = τ ⟨b.val / 2, sx_half_lt b⟩ := Fin.ext (by omega)
  have hq' := τ.injective hq
  have hab : a.val / 2 = b.val / 2 := congrArg Fin.val hq'
  have hbit : sxBit (ε ⟨a.val / 2, sx_half_lt a⟩) (a.val % 2) =
      sxBit (ε ⟨b.val / 2, sx_half_lt b⟩) (b.val % 2) := by omega
  rw [hq'] at hbit
  apply Fin.ext
  unfold sxBit at hbit
  split_ifs at hbit <;> omega

/-- Pairs permuted by `τ`, flipped by `ε`, everything scaled by `a`. -/
def sxDE (τ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (a : Letter) (ha : a ≠ 0) :
    Embed (2*k) (Fin (2*k)) :=
  ⟨sxDSite τ ε, sxDSite_inj τ ε, fun _ => a, fun _ => ha⟩

theorem sxDE_le (τ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (a : Letter) (ha : a ≠ 0) :
    (sxDE τ ε a ha).image (dCode k) ≤ dCode k := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨h1, h2⟩ := dCode_le hu
  have hpair : ∀ j : Fin (2*k), u j = u (fstSite ⟨j.val / 2, sx_half_lt j⟩) := by
    intro j
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h
    · congr 1; exact Fin.ext (by simp only [fstSite]; omega)
    · rw [h1]; congr 1; exact Fin.ext (by simp only [sndSite]; omega)
  have hval : ∀ p : Fin k, (sxDE τ ε a ha).toLin u (fstSite p) = a * u (fstSite (τ.symm p)) ∧
      (sxDE τ ε a ha).toLin u (sndSite p) = a * u (fstSite (τ.symm p)) := by
    intro p
    have hq := (τ.symm p).isLt
    let j1 : Fin (2*k) := ⟨2 * (τ.symm p).val + (if ε (τ.symm p) then 1 else 0), by
      split_ifs <;> omega⟩
    let j2 : Fin (2*k) := ⟨2 * (τ.symm p).val + (if ε (τ.symm p) then 0 else 1), by
      split_ifs <;> omega⟩
    have d1 : j1.val / 2 = (τ.symm p).val := by simp only [j1]; split_ifs <;> omega
    have d2 : j2.val / 2 = (τ.symm p).val := by simp only [j2]; split_ifs <;> omega
    have e1 : sxDSite τ ε j1 = fstSite p := by
      apply Fin.ext
      rw [sxDSite_val τ ε j1 _ d1, Equiv.apply_symm_apply]
      simp only [fstSite, sxBit, j1]
      split_ifs <;> omega
    have e2 : sxDSite τ ε j2 = sndSite p := by
      apply Fin.ext
      rw [sxDSite_val τ ε j2 _ d2, Equiv.apply_symm_apply]
      simp only [sndSite, sxBit, j2]
      split_ifs <;> omega
    have t1 := (sxDE τ ε a ha).toLin_site u j1
    have t2 := (sxDE τ ε a ha).toLin_site u j2
    have f1 : (⟨j1.val / 2, sx_half_lt j1⟩ : Fin k) = τ.symm p := Fin.ext d1
    have f2 : (⟨j2.val / 2, sx_half_lt j2⟩ : Fin k) = τ.symm p := Fin.ext d2
    refine ⟨?_, ?_⟩
    · rw [← e1]
      refine t1.trans ?_
      rw [hpair j1, f1]; rfl
    · rw [← e2]
      refine t2.trans ?_
      rw [hpair j2, f2]; rfl
  apply mem_dCode_of
  · intro p; rw [(hval p).1, (hval p).2]
  · rw [Finset.sum_congr rfl (fun p _ => (hval p).1), ← Finset.mul_sum,
      Equiv.sum_comp τ.symm (fun q => u (fstSite q)), h2, mul_zero]

/-! ## Pair words -/

theorem sx_pairWord_site (d : Letter) (z : Fin k → Letter) (τ : Equiv.Perm (Fin k))
    (ε : Fin k → Bool) (j : Fin (2*k)) :
    cosetPairWord k d z (sxDSite τ ε j) = z (τ ⟨j.val / 2, sx_half_lt j⟩) +
      if sxBit (ε ⟨j.val / 2, sx_half_lt j⟩) (j.val % 2) = 0 then 0 else d := by
  have hb := sxBit_lt (ε ⟨j.val / 2, sx_half_lt j⟩) (j.val % 2)
  have hv := sxDSite_val τ ε j ⟨j.val / 2, sx_half_lt j⟩ rfl
  unfold cosetPairWord
  have e1 : (⟨(sxDSite τ ε j).val / 2, sx_half_lt _⟩ : Fin k) = τ ⟨j.val / 2, sx_half_lt j⟩ :=
    Fin.ext (by show (sxDSite τ ε j).val / 2 = _; rw [hv]; omega)
  have e2 : (sxDSite τ ε j).val % 2 = sxBit (ε ⟨j.val / 2, sx_half_lt j⟩) (j.val % 2) := by
    rw [hv]; omega
  rw [e1, e2]

theorem sx_pairWord_add (d d' : Letter) (z w : Fin k → Letter) :
    cosetPairWord k d z + cosetPairWord k d' w = cosetPairWord k (d + d') (z + w) := by
  funext i
  simp only [cosetPairWord, Pi.add_apply]
  split_ifs <;> ring

theorem sx_weight_pairWord (d : Letter) (z : Fin k → Letter) :
    weight (cosetPairWord k d z) = ∑ p, pwL d (z p) :=
  pairWord_wt d z

theorem sx_pwL_zero : ∀ x : Letter, pwL 0 x = if x = 0 then 0 else 2 := by decide

theorem sx_pwL_ne : ∀ d x : Letter, d ≠ 0 → pwL d x = 1 + if x ≠ 0 ∧ x ≠ d then 1 else 0 := by
  decide

theorem sx_weight_pairWord_zero (z : Fin k → Letter) :
    weight (cosetPairWord k 0 z) = 2 * (Finset.univ.filter fun p => z p ≠ 0).card := by
  rw [sx_weight_pairWord, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sx_pwL_zero]
  split_ifs <;> simp_all

theorem sx_goodPair : ∀ zq d : Letter, d ≠ 0 → (zq = 0 ∨ zq = d) → ∀ i < 2,
    zq + (if sxBit (decide (zq = d)) i = 0 then 0 else d) = d * (if i = 1 then 1 else 0) := by
  decide

theorem sx_badPair : ∀ zp d : Letter, d ≠ 0 → zp ≠ 0 → zp ≠ d → ∀ i < 2,
    zp + (if sxBit (decide (zp = d * ⟨1, 1⟩)) i = 0 then 0 else d) =
      d * (⟨0, 1⟩ + if i = 1 then 1 else 0) := by
  decide

/-! ## The normal forms -/

/-- `(1, 1, 0, …, 0)`. -/
def sxR2 (k : ℕ) : Fin (2*k) → Letter := fun j => if j.val / 2 = 0 then 1 else 0

/-- `(0, 1, 0, 1, …)`. -/
def sxRK (k : ℕ) : Fin (2*k) → Letter := fun j => if j.val % 2 = 1 then 1 else 0

/-- `(ω, ω², 0, 1, …)`. -/
def sxRK1 (k : ℕ) : Fin (2*k) → Letter :=
  fun j => (if j.val / 2 = 0 then ⟨0, 1⟩ else 0) + if j.val % 2 = 1 then 1 else 0

theorem sxD_nf (hk : 4 ≤ k) {y : Fin (2*k) → Letter} (hy : Orth (dCode k) y)
    (h1 : 1 ≤ weight y) (h5 : weight y ≤ 5) (hl : ∀ u ∈ dCode k, weight y ≤ weight (y + u)) :
    ∃ f : Embed (2*k) (Fin (2*k)), f.image (dCode k) ≤ dCode k ∧
      ((∀ j, y (f.site j) = f.scale j * sxR2 k j) ∨
        (∀ j, y (f.site j) = f.scale j * sxRK k j) ∨
        (weight y = k + 1 ∧ ∀ j, y (f.site j) = f.scale j * sxRK1 k j)) := by
  have hk0 : 0 < k := by omega
  obtain ⟨d, z, rfl⟩ : ∃ d z, y = cosetPairWord k d z := ⟨_, _, sx_orth_pairWord hk0 hy⟩
  let o : Fin k := ⟨0, hk0⟩
  have hswap : ∀ (p q : Fin k), Equiv.swap o p q = p ↔ q = o := by
    intro p q
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  by_cases hd : d = 0
  · subst hd
    set P := Finset.univ.filter fun p => z p ≠ 0 with hP
    have hP1 : P.card ≤ 1 := by
      by_contra hc
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
      have hzq : z q ≠ 0 := (Finset.mem_filter.mp hq).2
      let w : Fin k → Letter := fun r => if r = p ∨ r = q then z q else 0
      have hu : cosetPairWord k 0 w ∈ dCode k := by
        apply mem_dCode_of
        · intro r; rw [pairWord_fst, pairWord_snd, add_zero]
        · simp only [pairWord_fst]
          rw [Finset.sum_eq_add p q hpq (fun c _ hc => if_neg (by tauto)) (by simp) (by simp)]
          simp only [true_or, or_true, if_true]
          exact twice _
      have hle := hl _ hu
      rw [sx_pairWord_add, add_zero, sx_weight_pairWord_zero, sx_weight_pairWord_zero, ← hP] at hle
      have hsub : (Finset.univ.filter fun r => (z + w) r ≠ 0) ⊆ P.erase q := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hr
        have hrq : r ≠ q := by
          rintro rfl
          have hwq : w r = z r := if_pos (Or.inr rfl)
          rw [hwq] at hr
          exact hr (twice _)
        rw [Finset.mem_erase]
        refine ⟨hrq, ?_⟩
        by_cases hrp : r = p
        · rw [hrp]; exact hp
        · have hw0 : w r = 0 := if_neg (by tauto)
          rw [hw0, add_zero] at hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      have hc' := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hq] at hc'
      omega
    have hPpos : 0 < P.card := by
      rw [sx_weight_pairWord_zero, ← hP] at h1; omega
    obtain ⟨p, hPp⟩ := Finset.card_eq_one.mp (by omega : P.card = 1)
    have hzp : z p ≠ 0 := by
      have : p ∈ P := by rw [hPp]; exact Finset.mem_singleton_self p
      exact (Finset.mem_filter.mp this).2
    have hzr : ∀ r, r ≠ p → z r = 0 := by
      intro r hr
      by_contra h
      have : r ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hPp, Finset.mem_singleton] at this
      exact hr this
    refine ⟨sxDE (Equiv.swap o p) (fun _ => false) (z p) hzp, sxDE_le _ _ _ _, Or.inl fun j => ?_⟩
    show cosetPairWord k 0 z (sxDSite (Equiv.swap o p) (fun _ => false) j) = z p * sxR2 k j
    rw [sx_pairWord_site]
    simp only [sxR2, ite_self, add_zero]
    by_cases hq0 : j.val / 2 = 0
    · have : (⟨j.val / 2, sx_half_lt j⟩ : Fin k) = o := Fin.ext hq0
      rw [this, Equiv.swap_apply_left, if_pos hq0, mul_one]
    · have : Equiv.swap o p ⟨j.val / 2, sx_half_lt j⟩ ≠ p := fun h =>
        hq0 (congrArg Fin.val ((hswap p _).mp h))
      rw [hzr _ this, if_neg hq0, mul_zero]
  · set B := Finset.univ.filter fun p => z p ≠ 0 ∧ z p ≠ d with hB
    have hwB : weight (cosetPairWord k d z) = k + B.card := by
      rw [sx_weight_pairWord, Finset.sum_congr rfl (fun p _ => sx_pwL_ne d (z p) hd),
        Finset.sum_add_distrib, Finset.card_filter]
      simp
    have hgood : ∀ q, q ∉ B → z q = 0 ∨ z q = d := by
      intro q hq
      by_contra h
      push Not at h
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases Nat.lt_or_ge B.card 1 with hB0 | hB0
    · have hB' : ∀ q, q ∉ B := fun q hq => by
        have := Finset.card_pos.mpr ⟨q, hq⟩; omega
      refine ⟨sxDE (Equiv.refl _) (fun q => decide (z q = d)) d hd, sxDE_le _ _ _ _,
        Or.inr (Or.inl fun j => ?_)⟩
      show cosetPairWord k d z (sxDSite (Equiv.refl _) (fun q => decide (z q = d)) j) =
        d * sxRK k j
      rw [sx_pairWord_site]
      simp only [Equiv.refl_apply, sxRK]
      have h2 : j.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      rw [sx_goodPair _ d hd (hgood _ (hB' _)) _ h2]
    · obtain ⟨p, hBp⟩ := Finset.card_eq_one.mp (by omega : B.card = 1)
      have hpB : p ∈ B := by rw [hBp]; exact Finset.mem_singleton_self p
      have hzp := (Finset.mem_filter.mp hpB).2
      have hrB : ∀ r, r ≠ p → r ∉ B := fun r hr h => hr (by rw [hBp] at h; simpa using h)
      let τ := Equiv.swap o p
      let ε : Fin k → Bool := fun q =>
        if q = o then decide (z p = d * ⟨1, 1⟩) else decide (z (τ q) = d)
      refine ⟨sxDE τ ε d hd, sxDE_le _ _ _ _, Or.inr (Or.inr ⟨by omega, fun j => ?_⟩)⟩
      show cosetPairWord k d z (sxDSite τ ε j) = d * sxRK1 k j
      rw [sx_pairWord_site]
      have h2 : j.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      simp only [sxRK1]
      by_cases hq0 : j.val / 2 = 0
      · have hqo : (⟨j.val / 2, sx_half_lt j⟩ : Fin k) = o := Fin.ext hq0
        have hε : ε o = decide (z p = d * ⟨1, 1⟩) := if_pos rfl
        rw [hqo, hε, show τ o = p from Equiv.swap_apply_left o p,
          sx_badPair _ d hd hzp.1 hzp.2 _ h2, if_pos hq0]
      · have hqo : (⟨j.val / 2, sx_half_lt j⟩ : Fin k) ≠ o := fun h => hq0 (congrArg Fin.val h)
        have hε : ε ⟨j.val / 2, sx_half_lt j⟩ = decide (z (τ ⟨j.val / 2, sx_half_lt j⟩) = d) :=
          if_neg hqo
        have hτ : τ ⟨j.val / 2, sx_half_lt j⟩ ≠ p := fun h => hqo ((hswap p _).mp h)
        rw [hε, sx_goodPair _ d hd (hgood _ (hrB _ hτ)) _ h2, if_neg hq0, zero_add]

end

end Bound27
