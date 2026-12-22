import A40.PauliTable
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Unitary realization, without a unitary in the certificate

We average over the Pauli words to intertwine a multiplicative signed
table with the original Pauli representation. The trace of this averaging
operator on the *matrix space* shows that some intertwiner is nonzero.
Its Gram matrix commutes with all matrices, so rescaling gives a unitary.
-/

open A40 A40.ManyBitPauli
open Matrix UnsolvedTargets
open scoped Fin.CommRing ComplexOrder
namespace A40
noncomputable section
variable {n : ℕ} {D : Action n}

def Action.average (D : Action n) (M : Register n) : Register n :=
  ∑ s, D.word s * M * pauliString s

theorem Action.zero_word (h : D.law) : D.word 0 = 1 := by
  rw [D.word_eq, h.2.1, h.1, string_zero]
  simp

theorem Action.intertwines (h : D.law) (M : Register n) (r : Labels n) :
    D.word r * D.average M = D.average M * pauliString r := by
  have term (s : Labels n) :
      D.word r * (D.word s * M * pauliString s) =
        D.word (join r s) * M * pauliString (join r s) * pauliString r := by
    have fact : pauliString (join r s) * pauliString r =
        unitPhase (twist r s) • pauliString s := by
      have adj := congrArg Matrix.conjTranspose (words_mul r s)
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        (string_hermitian _).eq] at adj
      have cancel : unitPhase (twist r s) * star (unitPhase (twist r s)) = 1 := by
        generalize twist r s = q
        fin_cases q <;> norm_num [unitPhase, Complex.star_def, Complex.I_mul_I]
      calc
        _ = ((unitPhase (twist r s) * star (unitPhase (twist r s))) •
          pauliString (join r s)) * pauliString r := by rw [cancel,one_smul]
        _ = _ := by rw [← smul_smul, ← adj, Matrix.smul_mul, Matrix.mul_assoc, string_square,
          mul_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (D.word_mul_iff r s).mpr (h.2.2 r s),
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (D.word (join r s) * M), fact,
      Matrix.mul_smul]
  rw [Action.average, Finset.mul_sum, Finset.sum_mul]
  simp_rw [term]
  exact Equiv.sum_comp (translate r) (fun s => D.word s * M * pauliString s * pauliString r)

theorem single_sandwich (A B : Register n) (i j : Bits n) :
    (A * (Matrix.single i j (1 : ℂ) : Register n) * B) i j = A i i * B j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk A, zero_mul]
  · simp

theorem Action.trace_average (h : D.law) :
    (∑ i : Bits n, ∑ j : Bits n, D.average (Matrix.single i j (1 : ℂ) : Register n) i j) =
      (2 : ℂ)^n * 2^n := by
  simp only [Action.average, Matrix.sum_apply, single_sandwich]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits n)))
    (t := (Finset.univ : Finset (Labels n)))]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  change (∑ s, (D.word s).trace * (pauliString s).trace) = _
  rw [Finset.sum_eq_single (0 : Labels n)]
  · rw [Action.zero_word h, ← string_zero (m := n), string_trace, if_pos rfl]
  · intro s _ hs
    rw [string_trace, if_neg hs,mul_zero]
  · simp

theorem Action.exists_nonzero (h : D.law) :
    ∃ M : Register n, D.average M ≠ 0 := by
  by_contra! hh
  have he := trace_average h
  simp [hh] at he

theorem intertwiner_gram {V : Register n} (hv : ∀ s, D.word s * V = V * pauliString s) :
    ∃ z : ℂ, Vᴴ * V = z • (1 : Register n) := by
  have eq (s : Labels n) : pauliString s * (Vᴴ * V) = Vᴴ * V * pauliString s := by
    have hs := congrArg Matrix.conjTranspose (hv s)
    simp only [Matrix.conjTranspose_mul, Action.word_star, (string_hermitian _).eq] at hs
    rw [← Matrix.mul_assoc, ← hs, Matrix.mul_assoc, hv, Matrix.mul_assoc]
  have com (M : Register n) : Commute M (Vᴴ * V) := by
    rw [expand M]
    change _ * _ = _ * _
    simp only [synth, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, eq]
  obtain ⟨z,hz⟩ := Matrix.mem_range_scalar_of_commute_single
    (M := Vᴴ * V) (fun i j _ => com _)
  exact ⟨z,by rw [← hz]; ext i j; by_cases hij : i = j <;> simp [hij,Matrix.scalar_apply]⟩

theorem normalize_intertwiner {V : Register n} (hv : ∀ s, D.word s * V = V * pauliString s)
    (hn : V ≠ 0) : ∃ U : Register n, Magic.clifford U ∧ D.agrees U := by
  obtain ⟨z,hz⟩ := intertwiner_gram hv
  have hnz : z ≠ 0 := by
    intro he
    apply hn
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hz,he,zero_smul,Matrix.trace_zero]
  have hp : 0 ≤ z := by
    have he := (Matrix.posSemidef_conjTranspose_mul_self V).diag_nonneg (i := 0)
    simpa [hz] using he
  obtain ⟨hp,hi⟩ := Complex.nonneg_iff.mp hp
  have hr : (z.re : ℂ) = z := Complex.ext rfl hi
  let a : ℂ := (Real.sqrt z.re : ℂ)⁻¹
  have ha : star a * a * z = 1 := by
    simp only [a, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp, hr, inv_mul_cancel₀ hnz]
  let U := a • V
  have h1 : Uᴴ * U = 1 := by
    rw [show U = a • V from rfl, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, hz, smul_smul, smul_smul, ha, one_smul]
  have h2 : U * Uᴴ = 1 := mul_eq_one_comm.mp h1
  have hag : D.agrees U := by
    apply Action.agrees_word.mpr
    intro s
    have hc : D.word s * U = U * pauliString s := by
      simp only [U, Matrix.mul_smul, Matrix.smul_mul, hv]
    rw [← hc, Matrix.mul_assoc, h2, mul_one]
  refine ⟨U,⟨h1,h2,fun s => ⟨D.image s,?_⟩⟩,hag⟩
  rw [hag s]
  split <;> simp

theorem Action.realize (h : D.law) : ∃ U : Register n, Magic.clifford U ∧ D.agrees U := by
  obtain ⟨M,hM⟩ := exists_nonzero h
  exact normalize_intertwiner (intertwines h M) hM

theorem finite_criterion : magicStateThreshold ↔
    ∃ m, ∃ D : Action (m+1), D.law ∧ pass (count D true) (count D false) = true := by
  rw [integer_criterion]
  constructor
  · rintro ⟨m,U,hu,D,hD,h⟩
    exact ⟨m,D,Action.law_of_agrees hD hu,h⟩
  · rintro ⟨m,D,hD,h⟩
    obtain ⟨U,hU,hA⟩ := Action.realize hD
    exact ⟨m,U,hU,D,hA,h⟩

#print axioms Action.realize
#print axioms finite_criterion
end
end A40
