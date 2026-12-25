import Bound27.Qubit.Bound

/-!
# The hypotheses of `m3_bound` can be met, and the bound is sharp

The trivial code on one qubit (`S = {1}`, decoded by the identity) satisfies every
hypothesis of `m3_bound`, and its output Bloch coordinates are exactly `t`
(`trivial_example`). So the hypotheses are consistent and `|t|` cannot be lowered.
-/

namespace Bound27.Qubit
open Matrix Theory.HermitianCode Finset

noncomputable section

theorem pauliString_zero {n : ℕ} : pauliString (0 : Fin n → Fin 4) = 1 := by
  rw [pauliString_eq]
  have : (toL ∘ (0 : Fin n → Fin 4)) = 0 := by
    funext k; simp [toL]
  rw [this, P_zero]

theorem pauliString_eq_one {n : ℕ} {s : Fin n → Fin 4} (h : pauliString s = 1) : s = 0 := by
  rw [pauliString_eq] at h
  have e : (1 : ℂ) • P (toL ∘ s) = (1 : ℂ) • P 0 := by rw [one_smul, one_smul, h, P_zero]
  have hs := (smul_P_inj e one_ne_zero).1
  funext k
  have := congrFun hs k
  simp only [Function.comp, Pi.zero_apply] at this
  exact (toL_eq_zero _).mp this

theorem neg_pauliString_ne_one {n : ℕ} (s : Fin n → Fin 4) : -pauliString s ≠ 1 := by
  intro h
  rw [pauliString_eq] at h
  have e : (-1 : ℂ) • P (toL ∘ s) = (1 : ℂ) • P 0 := by rw [neg_one_smul, one_smul, h, P_zero]
  have := (smul_P_inj e one_ne_zero).2
  norm_num at this

/-- The trivial code on one qubit: its stabilizer group is `{1}`. -/
def trivialCode : Stabilizer 1 where
  S := {1}
  one_mem := mem_singleton_self 1
  mul_mem g hg h hh := by
    rw [mem_singleton] at hg hh ⊢
    rw [hg, hh, one_mul]
  signed_pauli g hg := ⟨0, Or.inl (by rw [mem_singleton.mp hg, pauliString_zero])⟩
  neg_one_not_mem h := by
    have e := congrArg (fun M : Op 1 => M 0 0) (mem_singleton.mp h)
    simp only [neg_apply, one_apply_eq] at e
    norm_num at e

theorem trivial_projector : projector trivialCode = 1 := by
  simp [projector, trivialCode]

theorem trivial_codespace : Module.finrank ℂ (codespace trivialCode) = 2 := by
  have h : codespace trivialCode = ⊤ := by
    ext v
    simp [codespace, trivialCode]
  rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
  simp

theorem trivial_cycle : CycleInvariant trivialCode := by
  intro s
  constructor
  · intro h
    have hs := pauliString_eq_one (mem_singleton.mp h)
    subst hs
    have : (cycle ∘ (0 : Fin 1 → Fin 4)) = 0 := by funext k; simp [cycle]
    rw [this, pauliString_zero]
    exact mem_singleton_self 1
  · intro h
    exact absurd (mem_singleton.mp h) (neg_pauliString_ne_one s)

theorem one_clifford : IsClifford (1 : Op 1) :=
  ⟨by simp, fun s => ⟨s, Or.inl (by simp)⟩⟩

theorem trivial_decodes : Decodes trivialCode 1 0 := by
  rw [Decodes, trivial_projector]
  simp only [mul_one, conjTranspose_one]
  have : (fun k : Fin 1 => if k = 0 then (1 : Mat2) else ket0bra0) = fun _ => 1 := by
    funext k; rw [if_pos (Subsingleton.elim k 0)]
  rw [this, tensor_one]

theorem trace_input (n : ℕ) (t : ℝ) : trace (input n t) = 1 := by
  rw [input, tensor_trace]
  have h := pauli_rho 0 t
  rw [show pauli 0 = 1 from rfl, one_mul, if_pos rfl] at h
  simp [h]

/-- **Non-vacuity and sharpness.** The trivial one-qubit code meets every hypothesis of
`m3_bound`, and each of its output Bloch coordinates is exactly `t`. -/
theorem trivial_example :
    ∃ (G : Stabilizer 1) (U : Op 1) (out : Fin 1),
      Module.finrank ℂ (codespace G) = 2 ∧ CycleInvariant G ∧ IsClifford U ∧
      Decodes G U out ∧ ∀ (t : ℝ) (a : Fin 3), trace (pauli a.succ * output G U out t) = t := by
  refine ⟨trivialCode, 1, 0, trivial_codespace, trivial_cycle, one_clifford, trivial_decodes,
    fun t a => ?_⟩
  rw [output, trace_reduced, postselected, successProb, trivial_projector]
  simp only [one_mul, mul_one, conjTranspose_one, trace_input, inv_one, one_smul]
  rw [onQubit_eq, P_input]
  have hw : weight (Function.update (0 : Fin 1 → Letter) 0 (toL a.succ)) = 1 := by
    have hne : toL a.succ ≠ 0 := by
      rw [Ne, toL_eq_zero]; exact Fin.succ_ne_zero a
    classical
    simp only [weight]
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext k
    rw [Subsingleton.elim k 0]
    simp [hne]
  rw [hw, pow_one]

end

end Bound27.Qubit
