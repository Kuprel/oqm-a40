import Bound27.Qubit.Pauli

/-!
# Tensor products and Pauli strings of words over `𝔽₄`

`P x` is the Pauli string of `x : Fin n → Letter`. Products (`P_mul`), squares, traces
(`trace_PP`, `P_input`), uniqueness up to scalars (`smul_P_inj`), commutation through
the Hermitian form (`P_comm`), and the cycle as multiplication by `ω` (`cycle_eq`).
-/

namespace Bound27.Qubit
open Matrix Theory.HermitianCode Finset

noncomputable section

variable {n : ℕ}

theorem tensor_apply (A : Fin n → Mat2) (x y : Fin n → Fin 2) :
    tensor A x y = ∏ k, A k (x k) (y k) := rfl

theorem tensor_mul (A B : Fin n → Mat2) :
    tensor A * tensor B = tensor (fun k => A k * B k) := by
  ext x y
  simp only [mul_apply, tensor_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))).symm

theorem tensor_trace (A : Fin n → Mat2) : trace (tensor A) = ∏ k, trace (A k) :=
  (Fintype.prod_sum (fun i j => A i j j)).symm

theorem tensor_conjTranspose (A : Fin n → Mat2) :
    (tensor A)ᴴ = tensor (fun k => (A k)ᴴ) := by
  ext i j
  simp [tensor_apply, conjTranspose_apply, star_prod]

theorem tensor_one : tensor (fun _ : Fin n => (1 : Mat2)) = 1 := by
  ext x y
  rw [tensor_apply, one_apply]
  split_ifs with h
  · subst y; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [one_apply, if_neg hk])

theorem tensor_smul (c : Fin n → ℂ) (A : Fin n → Mat2) :
    tensor (fun k => c k • A k) = (∏ k, c k) • tensor A := by
  ext x y
  simp [tensor_apply, Finset.prod_mul_distrib]

theorem card_bits : Fintype.card (Fin n → Fin 2) = 2 ^ n := by simp

theorem trace_one_op : trace (1 : Op n) = 2 ^ n := by
  rw [trace_one, card_bits]; push_cast; ring

/-- The Pauli string of a word over `𝔽₄`. -/
def P (x : Fin n → Letter) : Op n := tensor fun k => P1 (x k)

theorem pauliString_eq (s : Fin n → Fin 4) : pauliString s = P (toL ∘ s) := by
  simp [pauliString, P, P1, fromL_toL]

theorem P_eq_pauliString (x : Fin n → Letter) : P x = pauliString (fromL ∘ x) := by
  rw [pauliString_eq]
  congr 1
  funext k
  simp [toL_fromL]

theorem cycle_eq (x : Fin n → Letter) :
    pauliString (cycle ∘ (fromL ∘ x)) = P (rot • x) := by
  rw [pauliString_eq]
  congr 1
  funext k
  simp [toL_cycle, toL_fromL]

theorem P_mul (x y : Fin n → Letter) :
    P x * P y = (∏ k, ph (x k) (y k)) • P (x + y) := by
  rw [P, P, tensor_mul]
  simp_rw [P1_mul]
  rw [tensor_smul]
  rfl

theorem P_sq (x : Fin n → Letter) : P x * P x = 1 := by
  rw [P, tensor_mul]
  simp_rw [P1_sq]
  exact tensor_one

theorem P_herm (x : Fin n → Letter) : (P x)ᴴ = P x := by
  rw [P, tensor_conjTranspose]
  simp_rw [P1_herm]

theorem P_zero : P (0 : Fin n → Letter) = 1 := by
  have h : P1 0 = 1 := by
    rw [P1, show fromL 0 = 0 by decide +kernel]; rfl
  simp only [P, Pi.zero_apply, h]
  exact tensor_one

theorem P_trace (x : Fin n → Letter) : trace (P x) = if x = 0 then 2 ^ n else 0 := by
  rw [P, tensor_trace]
  simp_rw [P1_trace]
  split_ifs with h
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg (by simpa using hk)])

theorem add_eq_zero_iff' (x y : Fin n → Letter) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    funext k
    have hk := congrFun h k
    simp only [Pi.add_apply, Pi.zero_apply] at hk
    have := twice (y k)
    calc x k = x k + y k + y k := by rw [add_assoc, this, add_zero]
      _ = y k := by rw [hk, zero_add]
  · rintro rfl
    funext k
    exact twice _

theorem trace_PP (x y : Fin n → Letter) :
    trace (P x * P y) = if x = y then 2 ^ n else 0 := by
  by_cases h : x = y
  · subst h; rw [P_sq, trace_one_op, if_pos rfl]
  · rw [P_mul, trace_smul, P_trace, if_neg ((add_eq_zero_iff' x y).not.mpr h), if_neg h,
      smul_zero]

theorem smul_P_inj {x y : Fin n → Letter} {c d : ℂ} (h : c • P x = d • P y) (hd : d ≠ 0) :
    x = y ∧ c = d := by
  have e := congrArg (fun M => trace (M * P y)) h
  simp only [smul_mul_assoc, trace_smul, trace_PP, if_pos rfl, smul_eq_mul] at e
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl] at e
    exact ⟨rfl, mul_right_cancel₀ h2 e⟩
  · rw [if_neg hxy, mul_zero] at e
    exact absurd (mul_eq_zero.mp e.symm) (by simp [hd, h2])

theorem P_ne_zero (x : Fin n → Letter) : P x ≠ 0 := by
  intro h
  have := P_sq x
  rw [h, zero_mul] at this
  have e := congrArg trace this
  rw [trace_zero, trace_one_op] at e
  exact pow_ne_zero n two_ne_zero e.symm

/-- `ε` of a sum is the product of the `ε`. -/
theorem εZ_sum (s : Finset (Fin n)) (f : Fin n → Letter) :
    ∏ k ∈ s, εZ (f k) = εZ (∑ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => simp [εZ_zero]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, εZ_add]

theorem P_comm (x y : Fin n → Letter) :
    P y * P x = (εZ (inner x y) : ℂ) • (P x * P y) := by
  rw [P_mul, P_mul, smul_smul, add_comm y x]
  congr 1
  simp_rw [ph_comm (x _) (y _)]
  rw [prod_mul_distrib, ← Int.cast_prod, εZ_sum]
  rfl

theorem P_input (x : Fin n → Letter) (t : ℝ) :
    trace (P x * input n t) = (t : ℂ) ^ weight x := by
  rw [P, input, tensor_mul, tensor_trace]
  simp_rw [P1_rho]
  rw [prod_ite, prod_const_one, one_mul, prod_const, weight]

theorem onQubit_eq (k : Fin n) (b : Fin 4) :
    onQubit k (pauli b) = P (Function.update 0 k (toL b)) := by
  rw [onQubit, P]
  congr 1
  funext j
  by_cases h : j = k
  · subst h; simp [P1, fromL_toL]
  · rw [if_neg h, Function.update_of_ne h, Pi.zero_apply, P1,
      show fromL 0 = 0 by decide +kernel]
    rfl

theorem ph_rot (a : Letter) : ph a (rot * a) = if a = 0 then 1 else Complex.I := by
  have h1 : ∀ b : Fin 4, fromL (rot * toL b) = cycle b := by decide +kernel
  have h2 : ∀ b : Fin 4, phF b (cycle b) = if b = 0 then 1 else Complex.I := by
    intro b; fin_cases b <;> simp [phF, cycle]
  obtain ⟨b, rfl⟩ : ∃ b, a = toL b := ⟨fromL a, (toL_fromL a).symm⟩
  rw [ph, h1, fromL_toL, h2]
  simp only [toL_eq_zero]

theorem rot_add : ∀ a : Letter, a + rot * a = rot ^ 2 * a := by decide +kernel

/-- `P(x) P(ωx) = i^{wt x} P(ω²x)`. -/
theorem P_mul_rot (x : Fin n → Letter) :
    P x * P (rot • x) = Complex.I ^ weight x • P (rot ^ 2 • x) := by
  have hx : x + rot • x = rot ^ 2 • x := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rot_add]
  have hp : ∏ k, ph (x k) ((rot • x) k) = Complex.I ^ weight x := by
    simp only [Pi.smul_apply, smul_eq_mul, ph_rot]
    rw [prod_ite, prod_const_one, one_mul, prod_const, weight]
  rw [P_mul, hx, hp]

end

end Bound27.Qubit
