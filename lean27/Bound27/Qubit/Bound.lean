import Bound27.Final
import Bound27.Qubit.Trace
import Bound27.Qubit.Positive

/-!
# The 27-input bound for qubit codes

**Theorem** (`m3_bound`). Take an `[[n,1]]` stabilizer code with `n ≤ 27` whose signed
stabilizer group is invariant under the simultaneous cycle `X → Y → Z → X`, the input
`ρ_t = ½(I + t(X + Y + Z))` on every qubit with `7t² ≤ 1`, postselection on the codespace
and decoding by a Clifford unitary to one output qubit. Then the postselection succeeds with
positive probability, and every Bloch coordinate `tr(σ ρ_out)` of the output (`σ = X, Y, Z`)
is real and at most `|t|` in absolute value.

The proof: the stabilizer group is `{i^{wt x} P(x) : x ∈ C}` for a Hermitian
self-orthogonal code `C` of dimension `m`, `n = 2m + 1` (`Stab`, `Dim`, `Logical`); the
decoder's logical operator is `±P(y)` with `y` of norm one orthogonal to `C`
(`Logical`); the code `D = {(a, a y + c)}` of length `n + 1 ≤ 28` is self-dual
(`Extend`); `tr(σ ρ_out) = ±t B₁(t) / A(t)` (`Trace`); `Bound27.bound` applied to `D`
gives `|B₁| ≤ A` (`extend_bound`); and `A > 0` (`Positive`).
-/

namespace Bound27.Qubit
open Matrix Theory.HermitianCode Finset

noncomputable section

/-- `Bound27.bound` for the extension: `|B₁(t)| ≤ A(t)`. -/
theorem extend_bound {n : ℕ} (C : Code (Fin n)) [Fintype C] (hC : Isotropic C)
    {y : Fin n → Letter} (hyy : Theory.HermitianCode.inner y y = 1)
    (hyC : ∀ x ∈ C, Theory.HermitianCode.inner y x = 0)
    (hlen : n = 2 * Module.finrank Letter C + 1) (hn : n ≤ 27) {t : ℝ} (ht : 7 * t ^ 2 ≤ 1) :
    |wOdd C y t| ≤ wEval C t := by
  classical
  have hD := extend_selfDual hC hyy hyC hlen
  have hcard : Fintype.card (Option (Fin n)) ≤ 28 := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have h1 := Bound27.bound (extend C y) hD hcard none true ht
  have h2 := Bound27.bound (extend C y) hD hcard none false ht
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  rw [target_extend hC hyy hyC] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **The one-output `M₃` bound through 27 inputs.** -/
theorem m3_bound {n : ℕ} (hn : n ≤ 27) (G : Stabilizer n)
    (hk : Module.finrank ℂ (codespace G) = 2) (hcyc : CycleInvariant G)
    (U : Op n) (hU : IsClifford U) (out : Fin n) (hdec : Decodes G U out)
    {t : ℝ} (ht : 7 * t ^ 2 ≤ 1) :
    (∃ p : ℝ, 0 < p ∧ successProb G t = p) ∧
    ∀ a : Fin 3, ∃ r : ℝ, trace (pauli a.succ * output G U out t) = r ∧ |r| ≤ |t| := by
  classical
  have hC := G.code_iso hcyc
  have hlen := length_eq hcyc hk
  have hA : 0 < wEval (code G hcyc) t := wEval_pos (code G hcyc) hC (by nlinarith)
  have hS : (0 : ℝ) < G.S.card := by exact_mod_cast G.card_pos
  have hp : successProb G t = (((G.S.card : ℝ)⁻¹ * wEval (code G hcyc) t : ℝ) : ℂ) := by
    rw [successProb, trace_proj_input hcyc]
    push_cast
    ring
  refine ⟨⟨_, by positivity, hp⟩, fun a => ?_⟩
  obtain ⟨y, c, hc, hL⟩ := logical_eq hU out a
  have horth := logical_orth hcyc hU hdec hc hL
  have hyy := logical_norm hcyc hk hU hdec hc hL
  have hB := extend_bound (code G hcyc) hC hyy horth hlen hn ht
  obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ, |ε| = 1 ∧ c * (-1) ^ (weight y / 2) = (ε : ℂ) := by
    rcases hc with rfl | rfl
    · exact ⟨(-1) ^ (weight y / 2), by simp, by push_cast; ring⟩
    · exact ⟨-(-1) ^ (weight y / 2), by simp, by push_cast; ring⟩
  refine ⟨ε * t * wOdd (code G hcyc) y t / wEval (code G hcyc) t, ?_, ?_⟩
  · rw [trace_output hU hdec a t, hL, trace_logical_input hcyc t c horth hyy, hp, hεc]
    have hA' : ((wEval (code G hcyc) t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    have hS' : ((G.S.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    push_cast at hA' hS' ⊢
    field_simp
  · rw [abs_div, abs_mul, abs_mul, abs_of_pos hA, hε, one_mul, div_le_iff₀ hA]
    exact mul_le_mul_of_nonneg_left hB (abs_nonneg t)

end

end Bound27.Qubit
