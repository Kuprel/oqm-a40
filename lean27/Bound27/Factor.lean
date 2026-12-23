import Bound27.Positivity
import Bound27.Link
import Bound27.Interval
import Bound27.Standard
import Bound27.FactorAux
import Bound27.FactorAux2

/-!
# The target polynomial, the interval, and self-dual factors

`target D root s t = 3A(t) + sB(t)` of Section 1 of the 23-input write-up.

* `target_of_lcode`: if every `L_{s,k}` is nonnegative, the target is
  nonnegative for `7t² ≤ 1` (the Bernstein argument of `Interval.lean`).
* `wEval_nonneg`: the enumerator `∑ (-t²)^{wt/2}` of an isotropic code is
  nonnegative for `3t² ≤ 1` (a mixture of pure T states and `I/2`).
* `target_factor`: a self-dual subcode on sites avoiding the root splits off as
  a direct factor; the target factors into its enumerator times the target of
  the rest, a self-dual code on fewer sites.
* `pair_factor`, `six_factor`, `eight_factor`: a weight-two word, a
  three-dimensional subcode on six sites, a four-dimensional one on eight.
-/

namespace Bound27
open Theory.HermitianCode Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `3A(t) + sB(t)`: words with a zero root count `3(-t²)^{wt/2}`, the others
`s(-t²)^{wt/2-1}`. -/
noncomputable def target (D : Code ι) [Fintype D] (root : ι) (s t : ℝ) : ℝ :=
  ∑ x : D, if x.val root = 0 then 3 * (-t^2)^(weight x.val / 2)
    else s * (-t^2)^(weight x.val / 2 - 1)

/-- The enumerator of a code at `-t²`. -/
noncomputable def wEval (F : Code ι) [Fintype F] (t : ℝ) : ℝ :=
  ∑ x : F, (-t^2)^(weight x.val / 2)

/-- **The interval.** Nonnegative `L_{s,k}` for all `k < N/2` give a nonnegative
target for `7t² ≤ 1`. -/
theorem target_of_lcode (D : Code ι) [Fintype D] (hD : SelfDual D) (root : ι) (sg : Bool)
    (h : ∀ k, k < Fintype.card ι / 2 → 0 ≤ Lcode D root (Fintype.card ι) sg k)
    {t : ℝ} (ht : 7 * t^2 ≤ 1) :
    0 ≤ target D root (if sg then 1 else -1) t := by
  have hN2 : 2 * Module.finrank Letter D = Fintype.card ι := hD.half
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨root⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = 2 * m + 2 := ⟨Module.finrank Letter D - 1, by omega⟩
  have hm' : (Fintype.card ι - 2) / 2 = m := by omega
  have hNm : Fintype.card ι / 2 = m + 1 := by omega
  have hy0 : 0 ≤ 7 * t^2 := by positivity
  have hsum : 0 ≤ ∑ k ∈ range (m+1), (Lcode D root (Fintype.card ι) sg k : ℝ) *
      (7 * t^2)^k * (1 - 7 * t^2)^(m-k) :=
    sum_nonneg fun k hk => mul_nonneg (mul_nonneg
      (by exact_mod_cast h k (by rw [hNm]; exact mem_range.mp hk)) (pow_nonneg hy0 _))
      (pow_nonneg (by linarith) _)
  have hword : ∀ x : D, ∑ k ∈ range (m+1),
      (Check.ell (Fintype.card ι) sg k (if x.val root = 0 then 0 else 1) (weight x.val) : ℝ) *
        (7 * t^2)^k * (1 - 7 * t^2)^(m-k)
      = 7^m * (if x.val root = 0 then 3 * (-t^2)^(weight x.val / 2)
          else (if sg then 1 else -1) * (-t^2)^(weight x.val / 2 - 1)) := by
    intro x
    obtain ⟨c, hc⟩ : ∃ c, weight x.val = 2 * c := ⟨_, (even_weight hD.iso x).symm⟩
    have h1 : 2 * c % 2 = 0 := by omega
    have h2 : 2 * c / 2 = c := by omega
    by_cases hr : x.val root = 0
    · have hcm : c ≤ m := by have := weight_lt_of_zero x.val root hr; omega
      have hell : ∀ k, (Check.ell (Fintype.card ι) sg k 0 (2 * c) : ℝ) =
          if c ≤ k then (3 * (-1)^c * 7^(m-c) : ℝ) * ((m-c).choose (k-c) : ℝ) else 0 := by
        intro k
        simp only [Check.ell, h1, h2, hm']
        split_ifs <;> push_cast <;> simp_all
      simp only [hr, if_true, hc, hell, h2]
      rw [bern_term m c hcm]
      have e7 : (7:ℝ)^m = 7^(m-c) * 7^c := by rw [← pow_add, Nat.sub_add_cancel hcm]
      rw [e7, mul_pow, neg_pow]
      ring
    · have hc1 : 1 ≤ c := by have := weight_pos_of_ne x.val root hr; omega
      have hcm : c - 1 ≤ m := by have := weight_le x.val; omega
      have hell : ∀ k, (Check.ell (Fintype.card ι) sg k 1 (2 * c) : ℝ) =
          if c - 1 ≤ k then ((if sg then 1 else -1) * (-1)^(c-1) * 7^(m-(c-1)) : ℝ) *
            ((m-(c-1)).choose (k-(c-1)) : ℝ) else 0 := by
        intro k
        have h3 : 2 * c ≠ 0 := by omega
        simp only [Check.ell, h1, h2, hm', h3]
        split_ifs <;> push_cast <;> simp_all
      simp only [hr, if_false, hc, hell, h2]
      rw [bern_term m (c-1) hcm]
      have e7 : (7:ℝ)^m = 7^(m-(c-1)) * 7^(c-1) := by rw [← pow_add, Nat.sub_add_cancel hcm]
      rw [e7, mul_pow, neg_pow]
      ring
  have e : ∑ k ∈ range (m+1), (Lcode D root (Fintype.card ι) sg k : ℝ) *
      (7 * t^2)^k * (1 - 7 * t^2)^(m-k) = 7^m * target D root (if sg then 1 else -1) t := by
    simp only [Lcode, Int.cast_sum, sum_mul]
    rw [sum_comm, target, mul_sum]
    exact sum_congr rfl fun x _ => hword x
  rw [e] at hsum
  exact nonneg_of_mul_nonneg_right hsum (by positivity)

/-- **Factor positivity.** -/
theorem wEval_nonneg (F : Code ι) [Fintype F] (hF : Isotropic F) {t : ℝ} (ht : 3 * t^2 ≤ 1) :
    0 ≤ wEval F t := by
  obtain ⟨p, hp0, hp1, hp2⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p^2 = 3 * t^2 :=
    ⟨Real.sqrt (3 * t^2), Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ht,
      Real.sq_sqrt (by positivity)⟩
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ 0 ≤ 1 - q ∧ 1 - 2 * q = p :=
    ⟨(1 - p) / 2, by linarith, by linarith, by ring⟩
  have key : 0 ≤ ∑ S : Finset ι, q ^ S.card * (1 - q) ^ (Fintype.card ι - S.card) *
      (diagonal F S : ℝ) :=
    sum_nonneg fun S _ => mul_nonneg (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq1 _))
      (by exact_mod_cast diagonal_nonneg hF S)
  have expand : ∑ S : Finset ι, q ^ S.card * (1 - q) ^ (Fintype.card ι - S.card) *
      (diagonal F S : ℝ) = ∑ x : F, ((-1:ℝ) ^ (weight x.val / 2) *
        3 ^ (Fintype.card ι - weight x.val / 2)) * p ^ (weight x.val) := by
    simp only [diagonal_eq hF, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hs := sum_subsets_sign (Theory.HermitianCode.supp x.val) q
    rw [hq] at hs
    rw [show weight x.val = (Theory.HermitianCode.supp x.val).card from rfl, ← hs, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  have each : ∀ x : F, ((-1:ℝ) ^ (weight x.val / 2) * 3 ^ (Fintype.card ι - weight x.val / 2))
      * p ^ (weight x.val) = 3 ^ Fintype.card ι * (-t^2)^(weight x.val / 2) := by
    intro x
    obtain ⟨w, hw⟩ : ∃ w, weight x.val = 2 * w := ⟨_, (even_weight hF x).symm⟩
    have hle : w ≤ Fintype.card ι := by have := weight_le x.val; omega
    rw [hw, Nat.mul_div_cancel_left w (by norm_num : 0 < 2), pow_mul, hp2]
    have e3 : (3:ℝ) ^ Fintype.card ι = 3 ^ (Fintype.card ι - w) * 3 ^ w := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [e3, mul_pow, neg_pow]
    ring
  rw [expand, sum_congr rfl fun x _ => each x, ← mul_sum] at key
  exact nonneg_of_mul_nonneg_right key (by positivity)

/-- The words of `D` supported off `S`, restricted to the other sites. -/
noncomputable def restrictCode (D : Code ι) (S : Finset ι) : Code {i // i ∉ S} :=
  (supported D Sᶜ).map (LinearMap.funLeft Letter Letter Subtype.val)

/-- If the words of `D` on `S` form a self-dual code there, so do those on the rest. -/
theorem factor_compl (D : Code ι) (hD : SelfDual D) (S : Finset ι)
    (hS : 2 * Module.finrank Letter (supported D S) = S.card) :
    2 * Module.finrank Letter (supported D Sᶜ) = Sᶜ.card := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (supported D S) (supported D Sᶜ)
  rw [sup_supported D hD.iso S hS, inf_supported D S, finrank_bot] at h
  have := hD.half
  rw [Finset.card_compl]
  omega

/-- **Splitting off a factor away from the root.** -/
theorem target_factor (D : Code ι) [Fintype D] (hD : SelfDual D) (root : ι) (S : Finset ι)
    (hroot : root ∉ S) (hS : 2 * Module.finrank Letter (supported D S) = S.card)
    [Fintype (supported D S)] [Fintype (restrictCode D S)] (s t : ℝ) :
    SelfDual (restrictCode D S) ∧
      target D root s t = wEval (supported D S) t * target (restrictCode D S) ⟨root, hroot⟩ s t := by
  classical
  have hc := factor_compl D hD S hS
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hv
    rw [restr_inner (fun i => i ∉ S) (compl_off ha)]
    exact hD.iso a (mem_supported'.mp ha).1 b (mem_supported'.mp hb).1
  · have e := finrank_map_restr (fun i => i ∉ S) (supported D Sᶜ) (fun x hx => compl_off hx)
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [Finset.card_compl] at hc
    unfold restrictCode
    rw [e]
    exact hc
  · let _ : Fintype (supported D Sᶜ) := Fintype.ofFinite _
    have hA : target D root s t = ∑ a : supported D S, ∑ b : supported D Sᶜ,
        (if (a.val + b.val) root = 0 then 3 * (-t^2)^(weight (a.val + b.val) / 2)
          else s * (-t^2)^(weight (a.val + b.val) / 2 - 1)) := by
      rw [target, ← Fintype.sum_prod_type']
      symm
      refine Fintype.sum_bijective (fun p => (⟨p.1.val + p.2.val,
        D.add_mem (mem_supported'.mp p.1.2).1 (mem_supported'.mp p.2.2).1⟩ : D))
        ⟨?_, ?_⟩ _ _ (fun p => rfl)
      · rintro ⟨a, b⟩ ⟨a', b'⟩ h
        have h' : a.val + b.val = a'.val + b'.val := congrArg Subtype.val h
        have ea : a.val = a'.val := by rw [← cut_add a.2 b.2, ← cut_add a'.2 b'.2, h']
        have eb : b.val = b'.val := by rw [ea] at h'; exact add_left_cancel h'
        simp only [Prod.mk.injEq]
        exact ⟨Subtype.ext ea, Subtype.ext eb⟩
      · intro x
        refine ⟨(⟨cut S x.val, cut_mem D hD.iso S hS x.2⟩,
          ⟨x.val - cut S x.val, sub_cut_mem D hD.iso S hS x.2⟩), ?_⟩
        apply Subtype.ext
        simp
    have hB : ∀ (a : supported D S) (b : supported D Sᶜ),
        (if (a.val + b.val) root = 0 then 3 * (-t^2)^(weight (a.val + b.val) / 2)
          else s * (-t^2)^(weight (a.val + b.val) / 2 - 1)) =
        (-t^2)^(weight a.val / 2) * (if b.val root = 0 then 3 * (-t^2)^(weight b.val / 2)
          else s * (-t^2)^(weight b.val / 2 - 1)) := by
      intro a b
      have har : a.val root = 0 := (mem_supported'.mp a.2).2 root hroot
      obtain ⟨α, hα⟩ : ∃ α, weight a.val = 2 * α :=
        ⟨_, (even_weight hD.iso ⟨a.val, (mem_supported'.mp a.2).1⟩).symm⟩
      obtain ⟨β, hβ⟩ : ∃ β, weight b.val = 2 * β :=
        ⟨_, (even_weight hD.iso ⟨b.val, (mem_supported'.mp b.2).1⟩).symm⟩
      rw [Pi.add_apply, har, zero_add, weight_add a.2 b.2, hα, hβ]
      by_cases hbr : b.val root = 0
      · rw [if_pos hbr, if_pos hbr, show (2 * α + 2 * β) / 2 = α + β by omega,
          show 2 * α / 2 = α by omega, show 2 * β / 2 = β by omega, pow_add]
        ring
      · have hb1 : 1 ≤ β := by have := weight_pos_of_ne b.val root hbr; omega
        rw [if_neg hbr, if_neg hbr, show (2 * α + 2 * β) / 2 - 1 = α + (β - 1) by omega,
          show 2 * α / 2 = α by omega, show 2 * β / 2 - 1 = β - 1 by omega, pow_add]
        ring
    have hC : ∑ b : supported D Sᶜ, (if b.val root = 0 then 3 * (-t^2)^(weight b.val / 2)
          else s * (-t^2)^(weight b.val / 2 - 1)) =
        target (restrictCode D S) ⟨root, hroot⟩ s t := by
      rw [target]
      refine Fintype.sum_bijective (fun b => (⟨LinearMap.funLeft Letter Letter
        (Subtype.val : {i // i ∉ S} → ι) b.val, Submodule.mem_map_of_mem b.2⟩ :
          restrictCode D S)) ⟨?_, ?_⟩ _ _ ?_
      · intro b b' h
        exact Subtype.ext (restr_inj (fun i => i ∉ S) (compl_off b.2) (compl_off b'.2)
          (congrArg Subtype.val h))
      · intro y
        obtain ⟨b, hb, e⟩ := Submodule.mem_map.mp y.2
        exact ⟨⟨b, hb⟩, Subtype.ext e⟩
      · intro b
        simp only [LinearMap.funLeft_apply]
        rw [weight_restr (fun i => i ∉ S) (compl_off b.2)]
        rfl
    rw [hA, sum_congr rfl fun a _ => sum_congr rfl fun b _ => hB a b, wEval, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, hC]

/-- A weight-two word spans a self-dual code on its two sites. -/
theorem pair_factor (D : Code ι) (hD : SelfDual D) {x : ι → Letter} (hx : x ∈ D)
    (hw : weight x = 2) : 2 * Module.finrank Letter (supported D (supp x)) = (supp x).card := by
  refine half_of_le D hD.iso (supp x) (k := 1)
    (by rw [show (supp x).card = weight x from rfl, hw]) ?_
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [weight_eq_sum] at hw
    simp at hw
  have hmem : x ∈ supported D (supp x) :=
    mem_supported'.mpr ⟨hx, fun i hi => by simpa [supp] using hi⟩
  calc 1 = Module.finrank Letter (Letter ∙ x) := (finrank_span_singleton hx0).symm
    _ ≤ _ := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)

/-- A subcode of dimension at least `k` on `2k` sites is self-dual there. -/
theorem half_factor (D : Code ι) (hD : SelfDual D) (S : Finset ι) {k : ℕ} (hS : S.card = 2 * k)
    (hk : k ≤ Module.finrank Letter (supported D S)) :
    2 * Module.finrank Letter (supported D S) = S.card :=
  half_of_le D hD.iso S hS hk

end Bound27
