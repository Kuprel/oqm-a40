import Bound27.Qubit.Stab
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection

/-!
# The code projector and the size of the group

`Π = |S|⁻¹ ∑ g` absorbs every element of the group (`mul_projector`, `projector_mul`),
is idempotent, and projects onto the codespace. Its trace is `2ⁿ / |S|`, so a codespace
of dimension two means `2ⁿ = 2 |S|` (`two_pow_eq`).
-/

namespace Bound27.Qubit
open Matrix Theory.HermitianCode Finset

noncomputable section

variable {n : ℕ} (G : Stabilizer n)

namespace Stabilizer

theorem card_pos : 0 < G.S.card := Finset.card_pos.mpr ⟨1, G.one_mem⟩

theorem card_ne_zero : (G.S.card : ℂ) ≠ 0 := by
  exact_mod_cast (G.card_pos).ne'

theorem sum_mul_left {g : Op n} (hg : g ∈ G.S) : ∑ h ∈ G.S, g * h = ∑ h ∈ G.S, h := by
  refine Finset.sum_nbij' (fun h => g * h) (fun h => g * h) (fun h hh => G.mul_mem _ hg _ hh)
    (fun h hh => G.mul_mem _ hg _ hh) (fun h _ => ?_) (fun h _ => ?_) (fun h _ => rfl)
  · rw [← mul_assoc, G.sq_eq_one hg, one_mul]
  · rw [← mul_assoc, G.sq_eq_one hg, one_mul]

theorem sum_mul_right {g : Op n} (hg : g ∈ G.S) : ∑ h ∈ G.S, h * g = ∑ h ∈ G.S, h := by
  refine Finset.sum_nbij' (fun h => h * g) (fun h => h * g) (fun h hh => G.mul_mem _ hh _ hg)
    (fun h hh => G.mul_mem _ hh _ hg) (fun h _ => ?_) (fun h _ => ?_) (fun h _ => rfl)
  · rw [mul_assoc, G.sq_eq_one hg, mul_one]
  · rw [mul_assoc, G.sq_eq_one hg, mul_one]

theorem mul_projector {g : Op n} (hg : g ∈ G.S) : g * projector G = projector G := by
  rw [projector, mul_smul_comm, Finset.mul_sum, G.sum_mul_left hg]

theorem projector_mul {g : Op n} (hg : g ∈ G.S) : projector G * g = projector G := by
  rw [projector, smul_mul_assoc, Finset.sum_mul, G.sum_mul_right hg]

theorem projector_sq : projector G * projector G = projector G := by
  have e : projector G * projector G =
      ((G.S.card : ℂ)⁻¹) • ∑ g ∈ G.S, g * projector G := by
    rw [projector, smul_mul_assoc, Finset.sum_mul]
  rw [e, Finset.sum_congr rfl fun g hg => G.mul_projector hg, sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ G.card_ne_zero, one_smul]

theorem trace_mem [DecidableEq (Op n)] {g : Op n} (hg : g ∈ G.S) :
    trace g = if g = 1 then 2 ^ n else 0 := by
  obtain ⟨x, rfl | rfl⟩ := G.signed_P hg
  · rw [P_trace]
    by_cases hx : x = 0
    · subst hx; rw [P_zero]; simp
    · rw [if_neg hx, if_neg]
      intro h
      have := smul_P_inj (show (1 : ℂ) • P x = (1 : ℂ) • P 0 by rw [P_zero, h])
        one_ne_zero
      exact hx this.1
  · rw [trace_neg, P_trace]
    by_cases hx : x = 0
    · subst hx; rw [P_zero] at hg; exact absurd hg G.neg_one_not_mem
    · rw [if_neg hx, if_neg, neg_zero]
      intro h
      have := smul_P_inj (show (-1 : ℂ) • P x = (1 : ℂ) • P 0 by rw [P_zero, neg_one_smul, h, one_smul])
        one_ne_zero
      exact hx this.1

theorem trace_projector : trace (projector G) = 2 ^ n / G.S.card := by
  classical
  rw [projector, trace_smul, trace_sum, Finset.sum_congr rfl fun g hg => G.trace_mem hg,
    sum_ite_eq' G.S 1, if_pos G.one_mem, smul_eq_mul, div_eq_inv_mul]

theorem projector_ne_zero : projector G ≠ 0 := by
  intro h
  have := G.trace_projector
  rw [h, trace_zero] at this
  exact div_ne_zero (pow_ne_zero n two_ne_zero) G.card_ne_zero this.symm

theorem isProj : LinearMap.IsProj (codespace G) (Matrix.toLin' (projector G)) where
  map_mem v := by
    intro g hg
    rw [Matrix.toLin'_apply, mulVec_mulVec, G.mul_projector hg]
  map_id v hv := by
    rw [Matrix.toLin'_apply, projector, smul_mulVec, Matrix.sum_mulVec]
    rw [Finset.sum_congr rfl fun g hg => hv g hg, sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ G.card_ne_zero, one_smul]

theorem finrank_eq : (Module.finrank ℂ (codespace G) : ℂ) = 2 ^ n / G.S.card := by
  rw [← G.isProj.trace, Matrix.trace_toLin'_eq, trace_projector]

/-- An `[[n,1]]` code: `2ⁿ = 2 |S|`. -/
theorem two_pow_eq (hk : Module.finrank ℂ (codespace G) = 2) : 2 ^ n = 2 * G.S.card := by
  have h := G.finrank_eq
  rw [hk] at h
  have h2 : (2 : ℂ) ^ n = 2 * G.S.card := by
    rw [eq_div_iff G.card_ne_zero] at h
    rw [← h]; push_cast; ring
  exact_mod_cast h2

end Stabilizer

end

end Bound27.Qubit
