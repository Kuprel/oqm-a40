import Bound27.Qubit.Logical
import Bound27.Qubit.Reduced
import Bound27.Qubit.Extend

/-!
# The two traces

* `trace_proj_input`: `tr(Π ρ_t^{⊗n}) = |S|⁻¹ A(t)` with `A = wEval (code G)`.
* `trace_logical_input`: for the logical operator `L = c P(y)`,
  `tr(L Π ρ_t^{⊗n}) = |S|⁻¹ c (-1)^{⌊wt y / 2⌋} t B₁(t)` with `B₁ = wOdd (code G) y`.
  The phase of `P(y) P(x)` is fixed by the orthogonality of `y` and `x` (`phase_prod`).
* `trace_output`: `tr(σ ρ_out) = tr(L Π ρ_t^{⊗n}) / tr(Π ρ_t^{⊗n})`.
-/

namespace Bound27.Qubit
open Matrix Theory.HermitianCode Finset

noncomputable section

variable {n : ℕ}

/-! ## The phase of a product of two words -/

/-- The additive character with kernel `{0, ω²}`. -/
def θZ (z : Letter) : ℤ := if z = 0 ∨ z = rot ^ 2 then 1 else -1

theorem θZ_add : ∀ a b : Letter, θZ (a + b) = θZ a * θZ b := by decide +kernel
theorem θZ_zero : θZ 0 = 1 := by decide +kernel

/-- `θ` on labels. -/
def θF : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![1, -1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1]]

theorem θF_eq : ∀ a b : Fin 4, θZ (toL a ^ 2 * toL b) = θF a b := by decide +kernel
theorem toL_add : ∀ a b : Fin 4, toL a + toL b = toL (addF a b) := by decide +kernel

theorem site_F (a b : Fin 4) :
    (if b = 0 then 1 else Complex.I) * phF a b * (if a = 0 then 1 else Complex.I) =
      (if addF a b = 0 then 1 else Complex.I) * (θF a b : ℂ) := by
  fin_cases a <;> fin_cases b <;> simp [phF, θF, addF] <;> ring_nf <;> simp [Complex.I_sq]

/-- One site: `i^{[b≠0]} ph(a,b) i^{[a≠0]} = i^{[a+b≠0]} θ(a²b)`. -/
theorem site (a b : Letter) :
    (if b = 0 then 1 else Complex.I) * ph a b * (if a = 0 then 1 else Complex.I) =
      (if a + b = 0 then 1 else Complex.I) * (θZ (a ^ 2 * b) : ℂ) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = toL a' := ⟨fromL a, (toL_fromL a).symm⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = toL b' := ⟨fromL b, (toL_fromL b).symm⟩
  rw [ph, fromL_toL, fromL_toL, θF_eq, toL_add]
  simp only [toL_eq_zero]
  exact site_F a' b'

theorem θZ_sum (s : Finset (Fin n)) (f : Fin n → Letter) :
    ∏ k ∈ s, θZ (f k) = θZ (∑ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => simp [θZ_zero]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, θZ_add]

theorem prod_ite_I (x : Fin n → Letter) :
    ∏ k, (if x k = 0 then 1 else Complex.I) = Complex.I ^ weight x := by
  rw [prod_ite, prod_const_one, one_mul, prod_const, weight]

/-- `i^{wt x} ph(y, x) i^{wt y} = i^{wt(y+x)} θ(⟨y, x⟩)`. -/
theorem phase_prod (x y : Fin n → Letter) :
    Complex.I ^ weight x * (∏ k, ph (y k) (x k)) * Complex.I ^ weight y =
      Complex.I ^ weight (y + x) * (θZ (Theory.HermitianCode.inner y x) : ℂ) := by
  rw [← prod_ite_I x, ← prod_ite_I y, ← prod_ite_I (y + x), Theory.HermitianCode.inner,
    ← θZ_sum, Int.cast_prod, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  exact site (y k) (x k)

/-! ## Sums over the group -/

variable {G : Stabilizer n}

theorem sum_S (hcyc : CycleInvariant G) [Fintype (code G hcyc)] (f : Op n → ℂ) :
    ∑ g ∈ G.S, f g = ∑ x : code G hcyc, f (Complex.I ^ weight x.val • P x.val) := by
  classical
  rw [S_eq_image hcyc, sum_image]
  · exact Finset.sum_subtype _ (by simp) _
  · intro x _ y _ hxy
    exact (smul_P_inj hxy (I_pow_ne_zero _)).1

theorem even_term {w : ℕ} (hw : 2 * (w / 2) = w) (t : ℝ) :
    Complex.I ^ w * (t : ℂ) ^ w = (((-t ^ 2) ^ (w / 2) : ℝ) : ℂ) := by
  rw [← hw, pow_mul, pow_mul, ← mul_pow, Complex.I_sq, Nat.mul_div_cancel_left _ two_pos]
  push_cast
  ring

theorem odd_term {w : ℕ} (hw : w % 2 = 1) (t : ℝ) :
    Complex.I ^ w * (t : ℂ) ^ w = Complex.I * t * (((-t ^ 2) ^ (w / 2) : ℝ) : ℂ) := by
  have e : w = 2 * (w / 2) + 1 := by omega
  conv_lhs => rw [e]
  rw [pow_succ, pow_succ, pow_mul, pow_mul, Complex.I_sq]
  push_cast
  ring

/-- **The success probability.** `tr(Π ρ_t^{⊗n}) = |S|⁻¹ A(t)`. -/
theorem trace_proj_input (hcyc : CycleInvariant G) [Fintype (code G hcyc)] (t : ℝ) :
    trace (projector G * input n t) =
      ((G.S.card : ℂ)⁻¹) * ((wEval (code G hcyc) t : ℝ) : ℂ) := by
  rw [projector, smul_mul_assoc, Finset.sum_mul, trace_smul, trace_sum, smul_eq_mul,
    sum_S hcyc (fun g => trace (g * input n t))]
  congr 1
  rw [wEval]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [smul_mul_assoc, trace_smul, P_input, smul_eq_mul,
    even_term (G.even_weight' hcyc x.property) t]
  push_cast
  ring

/-- **The logical trace.** -/
theorem trace_logical_input (hcyc : CycleInvariant G) [Fintype (code G hcyc)] (t : ℝ)
    {y : Fin n → Letter} (c : ℂ)
    (horth : ∀ x ∈ code G hcyc, Theory.HermitianCode.inner y x = 0)
    (hyy : Theory.HermitianCode.inner y y = 1) :
    trace ((c • P y) * projector G * input n t) =
      ((G.S.card : ℂ)⁻¹) * (c * (-1) ^ (weight y / 2) * t * ((wOdd (code G hcyc) y t : ℝ) : ℂ)) := by
  have hy := weight_odd_of_norm hyy
  rw [projector, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, trace_smul,
    trace_sum, smul_eq_mul, sum_S hcyc (fun g => trace (c • P y * g * input n t))]
  congr 1
  rw [wOdd]
  push_cast
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hx := x.property
  have hodd := weight_odd_of_norm (inner_y_c (G.code_iso hcyc) hyy horth hx)
  have hph := phase_prod x.val y
  rw [horth x.val hx, θZ_zero, Int.cast_one, mul_one] at hph
  have hI : Complex.I ^ weight y ≠ 0 := I_pow_ne_zero _
  simp only [mul_smul_comm, smul_mul_assoc, P_mul, trace_smul, P_input, smul_eq_mul]
  apply mul_right_cancel₀ hI
  have hy2 : Complex.I ^ weight y = Complex.I * (-1) ^ (weight y / 2) := by
    have e : weight y = 2 * (weight y / 2) + 1 := by omega
    conv_lhs => rw [e]
    rw [pow_succ, pow_mul, Complex.I_sq, mul_comm]
  have hsq : ((-1 : ℂ) ^ (weight y / 2)) * (-1) ^ (weight y / 2) = 1 := by
    rw [← mul_pow]; norm_num
  calc Complex.I ^ weight x.val * (c * ((∏ k, ph (y k) (x.val k)) * (t : ℂ) ^ weight (y + x.val)))
        * Complex.I ^ weight y
      = c * ((Complex.I ^ weight x.val * (∏ k, ph (y k) (x.val k)) * Complex.I ^ weight y)
          * (t : ℂ) ^ weight (y + x.val)) := by ring
    _ = c * (Complex.I ^ weight (y + x.val) * (t : ℂ) ^ weight (y + x.val)) := by rw [hph]
    _ = c * (Complex.I * t * (((-t ^ 2) ^ (weight (y + x.val) / 2) : ℝ) : ℂ)) := by
        rw [odd_term hodd]
    _ = c * (-1) ^ (weight y / 2) * t * (((-t ^ 2) ^ (weight (y + x.val) / 2) : ℝ) : ℂ)
          * Complex.I ^ weight y := by
        rw [hy2]
        linear_combination (-(c * Complex.I * t * (((-t ^ 2) ^ (weight (y + x.val) / 2) : ℝ) : ℂ)))
          * hsq
    _ = _ := by push_cast; ring

theorem trace_conj (U X : Op n) (out : Fin n) (a : Fin 3) :
    trace (onQubit out (pauli a.succ) * (U * X * Uᴴ)) = trace (logical U out a * X) := by
  calc trace (onQubit out (pauli a.succ) * (U * X * Uᴴ))
      = trace ((onQubit out (pauli a.succ) * U * X) * Uᴴ) := by simp only [mul_assoc]
    _ = trace (Uᴴ * (onQubit out (pauli a.succ) * U * X)) := Matrix.trace_mul_comm _ _
    _ = trace (logical U out a * X) := by rw [logical]; simp only [mul_assoc]

theorem trace_sandwich {U : Op n} (hU : IsClifford U) {out : Fin n} (hdec : Decodes G U out)
    (a : Fin 3) (t : ℝ) :
    trace (logical U out a * (projector G * input n t * projector G)) =
      trace (logical U out a * projector G * input n t) := by
  set L := logical U out a
  set Q := projector G
  set R := input n t
  calc trace (L * (Q * R * Q))
      = trace ((L * Q * R) * Q) := by simp only [mul_assoc]
    _ = trace (Q * (L * Q * R)) := Matrix.trace_mul_comm _ _
    _ = trace ((Q * L * Q) * R) := by simp only [mul_assoc]
    _ = trace (L * Q * R) := by rw [proj_logical_proj hU hdec a]

/-- **The output.** `tr(σ ρ_out) = tr(L Π ρ_t^{⊗n}) / tr(Π ρ_t^{⊗n})`. -/
theorem trace_output {U : Op n} (hU : IsClifford U) {out : Fin n} (hdec : Decodes G U out)
    (a : Fin 3) (t : ℝ) :
    trace (pauli a.succ * output G U out t) =
      (successProb G t)⁻¹ * trace (logical U out a * projector G * input n t) := by
  rw [output, trace_reduced, trace_conj, postselected, mul_smul_comm, trace_smul, smul_eq_mul,
    trace_sandwich hU hdec a t]

end

end Bound27.Qubit
