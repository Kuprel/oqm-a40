import Bound27.Qubit.Dim

/-!
# The logical operator of a Clifford decoder

For a Clifford `U` decoding the code to the qubit `out`, the logical operator
`L = U† σ_out U` of a Pauli `σ` on the output is a signed Pauli string `c P(y)`
(`logical_eq`) that commutes with the code projector (`logical_comm`). Its label `y`
is Hermitian-orthogonal to the code (`logical_orth`) and not in it (`logical_not_mem`).
The code has dimension `m` with `n = 2m + 1` (`length_eq`), so `y` has odd weight and
norm one (`logical_norm`).
-/

namespace Bound27.Qubit
open Matrix Theory.HermitianCode Finset

noncomputable section

variable {n : ℕ}

/-- The projector onto the states whose qubits other than `out` are all `|0⟩`. -/
def Qproj (out : Fin n) : Op n := tensor fun k => if k = out then 1 else ket0bra0

theorem unitary_right {U : Op n} (hU : IsClifford U) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp hU.1

theorem toL_comp_inj {s s' : Fin n → Fin 4} (h : toL ∘ s = toL ∘ s') : s = s' := by
  funext k
  have := congrFun h k
  simp only [Function.comp] at this
  rw [← fromL_toL (s k), this, fromL_toL]

/-- Conjugation by the inverse of a Clifford also maps Pauli strings to signed Pauli strings. -/
theorem clifford_inv {U : Op n} (hU : IsClifford U) (r : Fin n → Letter) :
    ∃ (x : Fin n → Letter) (c : ℂ), (c = 1 ∨ c = -1) ∧ Uᴴ * P r * U = c • P x := by
  have hUU := unitary_right hU
  choose f hf using hU.2
  have conj : ∀ M : Op n, Uᴴ * (U * M * Uᴴ) * U = M := by
    intro M
    calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by noncomm_ring
      _ = M := by rw [hU.1, one_mul, mul_one]
  have sgn : ∀ s, ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ U * pauliString s * Uᴴ = c • pauliString (f s) := by
    intro s
    rcases hf s with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
  have inj : Function.Injective f := by
    intro s s' hss
    obtain ⟨c, hc, h⟩ := sgn s
    obtain ⟨c', hc', h'⟩ := sgn s'
    have e1 := conj (pauliString s)
    have e2 := conj (pauliString s')
    rw [h] at e1
    rw [h', ← hss] at e2
    have key : c' • pauliString s = c • pauliString s' := by
      rw [← e1, ← e2, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
        smul_smul, mul_comm]
    rw [pauliString_eq, pauliString_eq] at key
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    exact toL_comp_inj (smul_P_inj key hc0).1
  obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.mp inj) (fromL ∘ r)
  obtain ⟨c, hc, h⟩ := sgn s
  rw [hs, ← P_eq_pauliString] at h
  refine ⟨toL ∘ s, c, hc, ?_⟩
  have e := conj (pauliString s)
  rw [h, mul_smul_comm, smul_mul_assoc, pauliString_eq] at e
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  calc Uᴴ * P r * U = (c * c) • (Uᴴ * P r * U) := by rw [hcc, one_smul]
    _ = c • P (toL ∘ s) := by rw [mul_smul, e]

/-- The logical operator of the Pauli `pauli a.succ` on the output. -/
def logical (U : Op n) (out : Fin n) (a : Fin 3) : Op n :=
  Uᴴ * onQubit out (pauli a.succ) * U

theorem logical_eq {U : Op n} (hU : IsClifford U) (out : Fin n) (a : Fin 3) :
    ∃ (y : Fin n → Letter) (c : ℂ), (c = 1 ∨ c = -1) ∧ logical U out a = c • P y := by
  rw [logical, onQubit_eq]
  exact clifford_inv hU _

theorem onQubit_comm_Q (out : Fin n) (A : Mat2) :
    onQubit out A * Qproj out = Qproj out * onQubit out A := by
  rw [onQubit, Qproj, tensor_mul, tensor_mul]
  congr 1
  funext k
  by_cases h : k = out <;> simp [h]

variable {G : Stabilizer n}

theorem projector_eq {U : Op n} (hU : IsClifford U) {out : Fin n} (hdec : Decodes G U out) :
    projector G = Uᴴ * Qproj out * U := by
  rw [Qproj, ← hdec]
  calc projector G = (Uᴴ * U) * projector G * (Uᴴ * U) := by rw [hU.1, one_mul, mul_one]
    _ = Uᴴ * (U * projector G * Uᴴ) * U := by noncomm_ring

theorem logical_comm {U : Op n} (hU : IsClifford U) {out : Fin n} (hdec : Decodes G U out)
    (a : Fin 3) : logical U out a * projector G = projector G * logical U out a := by
  have hUU := unitary_right hU
  rw [projector_eq hU hdec, logical]
  calc Uᴴ * onQubit out (pauli a.succ) * U * (Uᴴ * Qproj out * U)
      = Uᴴ * (onQubit out (pauli a.succ) * (U * Uᴴ) * Qproj out) * U := by noncomm_ring
    _ = Uᴴ * (Qproj out * (U * Uᴴ) * onQubit out (pauli a.succ)) * U := by
        rw [hUU, mul_one, mul_one, onQubit_comm_Q]
    _ = Uᴴ * Qproj out * U * (Uᴴ * onQubit out (pauli a.succ) * U) := by noncomm_ring

theorem logical_sq {U : Op n} (hU : IsClifford U) (out : Fin n) (a : Fin 3) :
    logical U out a * logical U out a = 1 := by
  obtain ⟨y, c, hc, h⟩ := logical_eq hU out a
  rw [h, smul_mul_smul_comm, P_sq]
  rcases hc with rfl | rfl <;> norm_num

/-- `ΠLΠ = LΠ`. -/
theorem proj_logical_proj {U : Op n} (hU : IsClifford U) {out : Fin n} (hdec : Decodes G U out)
    (a : Fin 3) : projector G * logical U out a * projector G = logical U out a * projector G := by
  rw [← logical_comm hU hdec, mul_assoc, G.projector_sq]

/-- The label of the logical operator is orthogonal to the code. -/
theorem logical_orth (hcyc : CycleInvariant G) {U : Op n} (hU : IsClifford U) {out : Fin n}
    (hdec : Decodes G U out) {a : Fin 3} {y : Fin n → Letter} {c : ℂ} (hc : c = 1 ∨ c = -1)
    (hL : logical U out a = c • P y) : ∀ x ∈ code G hcyc, Theory.HermitianCode.inner y x = 0 := by
  have hε : ∀ x ∈ code G hcyc, εZ (Theory.HermitianCode.inner y x) = 1 := by
    intro x hx
    by_contra hne
    have hm : εZ (Theory.HermitianCode.inner y x) = -1 := (εZ_cases _).resolve_left hne
    set L := logical U out a
    set g := Complex.I ^ weight x • P x
    have hg : g ∈ G.S := G.sign_mem hcyc hx
    have anti : L * g = -(g * L) := by
      simp only [L, g, hL]
      rw [smul_mul_smul_comm, smul_mul_smul_comm, P_comm y x, hm, Int.cast_neg, Int.cast_one,
        neg_one_smul, smul_neg, mul_comm c, neg_neg]
    have h1 := proj_logical_proj hU hdec a
    have h2 : projector G * L * projector G = -(projector G * L * projector G) := by
      calc projector G * L * projector G = projector G * (L * g) * projector G := by
            rw [mul_assoc (projector G) (L * g), mul_assoc L g, G.mul_projector hg, ← mul_assoc]
        _ = -(projector G * g * L * projector G) := by rw [anti]; noncomm_ring
        _ = -(projector G * L * projector G) := by rw [G.projector_mul hg]
    have h3 : projector G * L * projector G = 0 := by
      have : (2 : ℂ) • (projector G * L * projector G) = 0 := by
        rw [two_smul]; nth_rewrite 2 [h2]; exact add_neg_cancel _
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    rw [h1] at h3
    apply G.projector_ne_zero
    calc projector G = L * L * projector G := by rw [logical_sq hU out a, one_mul]
      _ = 0 := by rw [mul_assoc, h3, mul_zero]
  intro x hx
  have a1 := hε x hx
  have a2 := hε (rot • x) ((code G hcyc).smul_mem rot hx)
  rw [Theory.HermitianCode.inner_smul_right] at a2
  have key : ∀ z : Letter, εZ z = 1 → εZ (rot * z) = 1 → z = 0 := by decide +kernel
  exact key _ a1 a2

theorem trace_mat2_one : trace (1 : Mat2) = 2 := by simp [Matrix.trace_fin_two]
theorem trace_ket0 : trace ket0bra0 = 1 := by simp [ket0bra0, Matrix.trace_fin_two]

/-- The label of the logical operator is not in the code. -/
theorem logical_not_mem (hcyc : CycleInvariant G) {U : Op n} (hU : IsClifford U) {out : Fin n}
    (hdec : Decodes G U out) {a : Fin 3} {y : Fin n → Letter} {c : ℂ} (hc : c = 1 ∨ c = -1)
    (hL : logical U out a = c • P y) : y ∉ code G hcyc := by
  intro hy
  have hUU := unitary_right hU
  have hg := G.sign_mem hcyc hy
  have hk : (Complex.I ^ weight y) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  set k := c * (Complex.I ^ weight y)⁻¹
  have hk0 : k ≠ 0 := mul_ne_zero (by rcases hc with rfl | rfl <;> norm_num) (inv_ne_zero hk)
  have hLP : logical U out a * projector G = k • projector G := by
    have : logical U out a = k • (Complex.I ^ weight y • P y) := by
      rw [hL, smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one]
    rw [this, smul_mul_assoc, G.mul_projector hg]
  have e1 : U * (logical U out a * projector G) * Uᴴ = onQubit out (pauli a.succ) * Qproj out := by
    rw [logical, Qproj, ← hdec]
    calc U * (Uᴴ * onQubit out (pauli a.succ) * U * projector G) * Uᴴ
        = (U * Uᴴ) * onQubit out (pauli a.succ) * (U * projector G * Uᴴ) := by
          simp only [mul_assoc]
      _ = _ := by rw [hUU, one_mul]
  have e2 : U * (k • projector G) * Uᴴ = k • Qproj out := by
    rw [mul_smul_comm, smul_mul_assoc, Qproj, hdec]
  have e : onQubit out (pauli a.succ) * Qproj out = k • Qproj out := by
    rw [← e1, ← e2, hLP]
  have t1 := congrArg trace e
  rw [onQubit, Qproj, tensor_mul, tensor_trace, trace_smul, tensor_trace] at t1
  rw [Finset.prod_eq_zero (Finset.mem_univ out) (by
    simp [pauli_trace, Fin.succ_ne_zero])] at t1
  have t2 : ∏ k : Fin n, trace (if k = out then (1 : Mat2) else ket0bra0) = 2 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ out), if_pos rfl, trace_mat2_one]
    rw [Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj), trace_ket0]]
    simp
  rw [t2, smul_eq_mul] at t1
  exact hk0 (by linear_combination (-1/2 : ℂ) * t1)

/-- `n = 2 m + 1` where `m` is the dimension of the code. -/
theorem length_eq (hcyc : CycleInvariant G) (hk : Module.finrank ℂ (codespace G) = 2) :
    n = 2 * Module.finrank Letter (code G hcyc) + 1 := by
  classical
  have h1 := G.two_pow_eq hk
  rw [card_eq hcyc, Module.card_eq_pow_finrank (K := Letter), letters_card] at h1
  have : (2 : ℕ) ^ n = 2 ^ (2 * Module.finrank Letter (code G hcyc) + 1) := by
    rw [h1, pow_succ, pow_mul]; ring
  exact Nat.pow_right_injective le_rfl this

/-- The logical label has norm one (odd weight). -/
theorem logical_norm (hcyc : CycleInvariant G) (hk : Module.finrank ℂ (codespace G) = 2)
    {U : Op n} (hU : IsClifford U) {out : Fin n} (hdec : Decodes G U out) {a : Fin 3}
    {y : Fin n → Letter} {c : ℂ} (hc : c = 1 ∨ c = -1) (hL : logical U out a = c • P y) :
    Theory.HermitianCode.inner y y = 1 := by
  have horth := logical_orth hcyc hU hdec hc hL
  have hnot := logical_not_mem hcyc hU hdec hc hL
  have hlen := length_eq hcyc hk
  rw [self_weight]
  rcases Nat.even_or_odd (weight y) with ⟨j, hj⟩ | ⟨j, hj⟩
  · exfalso
    apply hnot
    refine (G.code_iso hcyc).maximal (by rw [Fintype.card_fin]; exact hlen) ?_ horth
    rw [self_weight, hj, Nat.cast_add, twice]
  · rw [hj, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      show (2 : Letter) = 0 from twice 1 ▸ (by norm_num), zero_mul, zero_add]

end

end Bound27.Qubit
