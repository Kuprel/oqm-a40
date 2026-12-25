import Bound27.Qubit.Example

/-!
# A three-qubit example with an entangling Clifford decoder

The code: the singlet on qubits `0` and `1`, with qubit `2` free. Its stabilizer group is
`{I, -XXI, -YYI, -ZZI}`, a `[[3,1]]` code. The decoder is
`U = (X ⊗ X ⊗ I)(H ⊗ I ⊗ I) CNOT₀₁`, which maps the singlet to `|00⟩`; the output is qubit `2`.

`singlet_example` shows that this code and decoder meet every hypothesis of `m3_bound`
(codespace of dimension two, invariance under `X → Y → Z → X`, `U` Clifford, `U` decodes to
qubit `2`), and that `U` is entangling: it maps the one-qubit string `XII` to `-ZXI`, which
no product of one-qubit gates does.

Matrices on three qubits are handled as Kronecker products (two qubits) ⊗ (one qubit).
-/

namespace Bound27.Qubit
open Matrix Finset
open scoped Kronecker

noncomputable section

/-! ### Pauli strings: injectivity and products -/

theorem pauliString_inj {n : ℕ} {s t : Fin n → Fin 4} (h : pauliString s = pauliString t) :
    s = t := by
  rw [pauliString_eq, pauliString_eq] at h
  have e : (1 : ℂ) • P (toL ∘ s) = (1 : ℂ) • P (toL ∘ t) := by rw [h]
  have hs := (smul_P_inj e one_ne_zero).1
  funext k
  have := congrArg fromL (congrFun hs k)
  simpa [fromL_toL] using this

theorem pauliString_ne_neg {n : ℕ} (s t : Fin n → Fin 4) : pauliString s ≠ -pauliString t := by
  intro h
  rw [pauliString_eq, pauliString_eq] at h
  have e : (1 : ℂ) • P (toL ∘ s) = (-1 : ℂ) • P (toL ∘ t) := by rw [one_smul, neg_one_smul, h]
  have := (smul_P_inj e (by norm_num)).2
  norm_num at this

theorem pauliString_mul {n : ℕ} (s t : Fin n → Fin 4) :
    pauliString s * pauliString t =
      (∏ k, phF (s k) (t k)) • pauliString (fun k => addF (s k) (t k)) := by
  rw [pauliString, pauliString, pauliString, tensor_mul, ← tensor_smul]
  congr 1
  funext k
  exact pauli_mul_F _ _

/-! ### Three qubits as (two qubits) ⊗ (one qubit) -/

/-- Matrices on two qubits, indexed by pairs of bits. -/
abbrev M4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Bit strings of length three as (pair of bits, bit). -/
abbrev Idx3 := (Fin 2 × Fin 2) × Fin 2

/-- The bijection `(a₀, a₁, a₂) ↦ ((a₀, a₁), a₂)`. -/
def split3 : (Fin 3 → Fin 2) ≃ Idx3 where
  toFun a := ((a 0, a 1), a 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv a := by funext k; fin_cases k <;> rfl
  right_inv p := rfl

@[simp] theorem split3_apply (a : Fin 3 → Fin 2) : split3 a = ((a 0, a 1), a 2) := rfl

/-- A matrix on `(two qubits) × (one qubit)` as an operator on three qubits. -/
def lift (K : Matrix Idx3 Idx3 ℂ) : Op 3 := K.submatrix split3 split3

theorem lift_mul (K L : Matrix Idx3 Idx3 ℂ) : lift K * lift L = lift (K * L) :=
  submatrix_mul_equiv K L split3 split3 split3

theorem lift_conjTranspose (K : Matrix Idx3 Idx3 ℂ) : (lift K)ᴴ = lift Kᴴ :=
  conjTranspose_submatrix K _ _

theorem lift_one : lift 1 = 1 := submatrix_one_equiv split3

theorem lift_smul (c : ℂ) (K : Matrix Idx3 Idx3 ℂ) : lift (c • K) = c • lift K := rfl

theorem lift_add (K L : Matrix Idx3 Idx3 ℂ) : lift (K + L) = lift K + lift L := rfl

theorem lift_neg (K : Matrix Idx3 Idx3 ℂ) : lift (-K) = -lift K := rfl

theorem tensor_eq3 (A : Fin 3 → Mat2) : tensor A = lift ((A 0 ⊗ₖ A 1) ⊗ₖ A 2) := by
  ext x y
  simp [tensor_apply, lift, Fin.prod_univ_three, mul_assoc]

theorem pauliString_eq3 (s : Fin 3 → Fin 4) :
    pauliString s = lift ((pauli (s 0) ⊗ₖ pauli (s 1)) ⊗ₖ pauli (s 2)) := tensor_eq3 _

/-! ### Conjugation -/

/-- Conjugation `A ↦ M A M†`. -/
def cj {ι : Type*} [Fintype ι] (M A : Matrix ι ι ℂ) : Matrix ι ι ℂ := M * A * Mᴴ

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem cj_mul (M N A : Matrix ι ι ℂ) : cj (M * N) A = cj M (cj N A) := by
  simp only [cj, conjTranspose_mul, Matrix.mul_assoc]

theorem cj_smul (M A : Matrix ι ι ℂ) (c : ℂ) : cj M (c • A) = c • cj M A := by
  simp only [cj, Matrix.mul_smul, Matrix.smul_mul]

theorem cj_neg (M A : Matrix ι ι ℂ) : cj M (-A) = -cj M A := by
  simp only [cj, Matrix.mul_neg, Matrix.neg_mul]

theorem cj_add (M A B : Matrix ι ι ℂ) : cj M (A + B) = cj M A + cj M B := by
  simp only [cj, Matrix.mul_add, Matrix.add_mul]

theorem cj_one_left [DecidableEq ι] (A : Matrix ι ι ℂ) : cj 1 A = A := by
  simp [cj]

omit [Fintype ι] [Fintype κ] in
theorem neg_kron (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  rw [← neg_one_smul ℂ A, smul_kronecker, neg_one_smul]

omit [Fintype ι] [Fintype κ] in
theorem kron_neg (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  rw [← neg_one_smul ℂ B, kronecker_smul, neg_one_smul]

theorem cj_kron (A C : Matrix ι ι ℂ) (B D : Matrix κ κ ℂ) :
    cj (A ⊗ₖ B) (C ⊗ₖ D) = cj A C ⊗ₖ cj B D := by
  simp only [cj, conjTranspose_kronecker, ← mul_kronecker_mul]

end

theorem lift_cj (K L : Matrix Idx3 Idx3 ℂ) : cj (lift K) (lift L) = lift (cj K L) := by
  simp only [cj, lift_conjTranspose, lift_mul]

/-! ### The gates and their action on Paulis -/

/-- The Hadamard gate `(1/√2) [[1, 1], [1, -1]]`. -/
def hadamard : Mat2 := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 1; 1, -1]

theorem sqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem hadamard_conjTranspose : hadamardᴴ = hadamard := by
  have hH : (!![1, 1; 1, -1] : Mat2)ᴴ = !![1, 1; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hadamard, conjTranspose_smul, hH]
  congr 1
  simp [Complex.conj_ofReal]

theorem cj_hadamard (A : Mat2) :
    cj hadamard A = (1 / 2 : ℂ) • (!![1, 1; 1, -1] * A * !![1, 1; 1, -1]) := by
  rw [cj, hadamard_conjTranspose, hadamard]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [sqrt2_inv_sq]

/-- Labels and signs of `H σ H†`: `X ↦ Z`, `Y ↦ -Y`, `Z ↦ X`. -/
def hT : Fin 4 → Fin 4 := ![0, 3, 2, 1]
def hS : Fin 4 → ℂ := ![1, 1, -1, 1]

theorem cj_hadamard_pauli (a : Fin 4) : cj hadamard (pauli a) = hS a • pauli (hT a) := by
  rw [cj_hadamard]
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, hS, hT, σX, σY, σZ] <;> ring

/-- Signs of `X σ X`: `Y ↦ -Y`, `Z ↦ -Z`. -/
def xS : Fin 4 → ℂ := ![1, 1, -1, -1]

theorem cj_X_pauli (a : Fin 4) : cj σX (pauli a) = xS a • pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cj, pauli, xS, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

/-- The basis map of `CNOT₀₁`: `(a, b) ↦ (a, b + a)`. -/
def cx (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 := (p.1, p.2 + p.1)

theorem cx_cx : ∀ p, cx (cx p) = p := by decide

/-- `CNOT` with control qubit `0` and target qubit `1`. -/
def cnot : M4 := Matrix.of fun i j => if i = cx j then 1 else 0

theorem cnot_apply (i k : Fin 2 × Fin 2) : cnot i k = if k = cx i then 1 else 0 := by
  have : (i = cx k) ↔ (k = cx i) := by
    constructor
    · rintro rfl; rw [cx_cx]
    · rintro rfl; rw [cx_cx]
  simp only [cnot, of_apply, this]

theorem cj_cnot (A : M4) (i j : Fin 2 × Fin 2) : cj cnot A i j = A (cx i) (cx j) := by
  simp [cj, mul_apply, conjTranspose_apply, cnot_apply]

/-- Labels and signs of `CNOT (σ ⊗ τ) CNOT`. -/
def cT : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(0, 0), (0, 1), (3, 2), (3, 3)], ![(1, 1), (1, 0), (2, 3), (2, 2)],
    ![(2, 1), (2, 0), (1, 3), (1, 2)], ![(3, 0), (3, 1), (0, 2), (0, 3)]]
def cS : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, 1, 1]]

theorem cj_cnot_pauli (a b : Fin 4) :
    cj cnot (pauli a ⊗ₖ pauli b) = cS a b • (pauli (cT a b).1 ⊗ₖ pauli (cT a b).2) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  rw [cj_cnot]
  fin_cases a <;> fin_cases b <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;>
    fin_cases j2 <;> simp [cx, cT, cS, pauli, σX, σY, σZ]

/-! ### Clifford gates on one and two qubits -/

/-- `c = ±1`. -/
def IsSign (c : ℂ) : Prop := c = 1 ∨ c = -1

theorem IsSign.mul {c d : ℂ} (hc : IsSign c) (hd : IsSign d) : IsSign (c * d) := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num [IsSign]

/-- A one-qubit Clifford: unitary, and it maps each Pauli to a Pauli up to sign. -/
def Cl1 (A : Mat2) : Prop :=
  Aᴴ * A = 1 ∧ ∀ a, ∃ b c, IsSign c ∧ cj A (pauli a) = c • pauli b

/-- A two-qubit Clifford: unitary, and it maps each `σ ⊗ τ` to some `σ' ⊗ τ'` up to sign. -/
def Cl2 (M : M4) : Prop :=
  Mᴴ * M = 1 ∧
    ∀ a b, ∃ a' b' c, IsSign c ∧ cj M (pauli a ⊗ₖ pauli b) = c • (pauli a' ⊗ₖ pauli b')

theorem Cl2.mul {M N : M4} (hM : Cl2 M) (hN : Cl2 N) : Cl2 (M * N) := by
  refine ⟨?_, fun a b => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM.1, Matrix.one_mul, hN.1]
  · obtain ⟨a', b', c, hc, e⟩ := hN.2 a b
    obtain ⟨a'', b'', d, hd, e'⟩ := hM.2 a' b'
    exact ⟨a'', b'', c * d, hc.mul hd, by rw [cj_mul, e, cj_smul, e', smul_smul]⟩

theorem Cl2.kron {A B : Mat2} (hA : Cl1 A) (hB : Cl1 B) : Cl2 (A ⊗ₖ B) := by
  refine ⟨?_, fun a b => ?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA.1, hB.1, one_kronecker_one]
  · obtain ⟨a', c, hc, e⟩ := hA.2 a
    obtain ⟨b', d, hd, e'⟩ := hB.2 b
    exact ⟨a', b', c * d, hc.mul hd,
      by rw [cj_kron, e, e', smul_kronecker, kronecker_smul, smul_smul]⟩

theorem cl1_one : Cl1 1 :=
  ⟨by simp, fun a => ⟨a, 1, Or.inl rfl, by rw [cj_one_left, one_smul]⟩⟩

theorem cl1_X : Cl1 σX := by
  refine ⟨?_, fun a => ⟨a, xS a, ?_, cj_X_pauli a⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [σX, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  · fin_cases a <;> simp [xS, IsSign]

theorem cl1_hadamard : Cl1 hadamard := by
  refine ⟨?_, fun a => ⟨hT a, hS a, ?_, cj_hadamard_pauli a⟩⟩
  · have h := cj_hadamard 1
    rw [cj, Matrix.mul_one, Matrix.mul_one, hadamard_conjTranspose] at h
    rw [hadamard_conjTranspose, h]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> norm_num
  · fin_cases a <;> simp [hS, IsSign]

theorem cl2_cnot : Cl2 cnot := by
  refine ⟨?_, fun a b => ⟨(cT a b).1, (cT a b).2, cS a b, ?_, cj_cnot_pauli a b⟩⟩
  · ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, conjTranspose_apply, cnot, cx,
        one_apply]
  · fin_cases a <;> fin_cases b <;> simp [cS, IsSign]

/-! ### The decoder -/

/-- The decoder on qubits `0, 1`: `(X ⊗ X)(H ⊗ I) CNOT₀₁`. -/
def decoder2 : M4 := (σX ⊗ₖ σX) * (hadamard ⊗ₖ 1) * cnot

/-- The decoder on three qubits: `decoder2 ⊗ I`. -/
def decoder : Op 3 := lift (decoder2 ⊗ₖ 1)

theorem cl2_decoder2 : Cl2 decoder2 :=
  ((Cl2.kron cl1_X cl1_X).mul (Cl2.kron cl1_hadamard cl1_one)).mul cl2_cnot

theorem decoder_clifford : IsClifford decoder := by
  obtain ⟨hu, hp⟩ := cl2_decoder2
  refine ⟨?_, fun s => ?_⟩
  · rw [decoder, lift_conjTranspose, lift_mul, conjTranspose_kronecker, ← mul_kronecker_mul, hu,
      conjTranspose_one, Matrix.one_mul, one_kronecker_one, lift_one]
  · obtain ⟨a', b', c, hc, e⟩ := hp (s 0) (s 1)
    refine ⟨![a', b', s 2], ?_⟩
    have key : decoder * pauliString s * decoderᴴ = c • pauliString ![a', b', s 2] := by
      rw [show decoder * pauliString s * decoderᴴ = cj decoder (pauliString s) from rfl,
        decoder, pauliString_eq3, pauliString_eq3, lift_cj, cj_kron, e, cj_one_left,
        smul_kronecker, lift_smul]
      simp
    rcases hc with rfl | rfl
    · left; rw [key, one_smul]
    · right; rw [key, neg_one_smul]

/-! ### The stabilizer group: the singlet on qubits `0, 1` -/

/-- `-σ_a ⊗ σ_a ⊗ I`. -/
def gg (a : Fin 4) : Op 3 := -pauliString ![a, a, 0]

theorem gg_mul_self (a : Fin 4) : gg a * gg a = 1 := by
  rw [gg, neg_mul_neg, pauliString_eq, P_sq]

theorem gg_mul (a b : Fin 4) :
    gg a * gg b = (phF a b * phF a b) • pauliString ![addF a b, addF a b, 0] := by
  rw [gg, gg, neg_mul_neg, pauliString_mul, Fin.prod_univ_three]
  have h : (fun k => addF (![a, a, 0] k) (![b, b, 0] k)) = ![addF a b, addF a b, 0] := by
    funext k; fin_cases k <;> rfl
  rw [h]
  congr 1
  simp [phF]

theorem gg12 : gg 1 * gg 2 = gg 3 := by rw [gg_mul]; simp [phF, addF, gg]
theorem gg21 : gg 2 * gg 1 = gg 3 := by rw [gg_mul]; simp [phF, addF, gg]
theorem gg13 : gg 1 * gg 3 = gg 2 := by rw [gg_mul]; simp [phF, addF, gg]
theorem gg31 : gg 3 * gg 1 = gg 2 := by rw [gg_mul]; simp [phF, addF, gg]
theorem gg23 : gg 2 * gg 3 = gg 1 := by rw [gg_mul]; simp [phF, addF, gg]
theorem gg32 : gg 3 * gg 2 = gg 1 := by rw [gg_mul]; simp [phF, addF, gg]

theorem one_ne_gg (a : Fin 4) : (1 : Op 3) ≠ gg a := fun h => neg_pauliString_ne_one _ h.symm

theorem gg_inj {a b : Fin 4} (h : gg a = gg b) : a = b := by
  have := congrFun (pauliString_inj (neg_inj.mp h)) 0
  simpa using this

theorem gg12_ne : gg 1 ≠ gg 2 := fun h => absurd (gg_inj h) (by decide)
theorem gg13_ne : gg 1 ≠ gg 3 := fun h => absurd (gg_inj h) (by decide)
theorem gg23_ne : gg 2 ≠ gg 3 := fun h => absurd (gg_inj h) (by decide)

theorem neg_one_ne_gg {a : Fin 4} (ha : a ≠ 0) : (-1 : Op 3) ≠ gg a := by
  intro h
  have := congrFun (pauliString_eq_one (neg_inj.mp h).symm) 0
  exact ha (by simpa using this)

open Classical in
/-- The singlet code: stabilizer group `{I, -XXI, -YYI, -ZZI}`. -/
def singletCode : Stabilizer 3 where
  S := {1, gg 1, gg 2, gg 3}
  one_mem := by simp
  mul_mem g hg h hh := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg hh ⊢
    rcases hg with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
      simp [gg_mul_self, gg12, gg21, gg13, gg31, gg23, gg32]
  signed_pauli g hg := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl pauliString_zero.symm⟩
    all_goals exact ⟨_, Or.inr rfl⟩
  neg_one_not_mem h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · have e := congrArg (fun M : Op 3 => M 0 0) h
      simp only [one_apply_eq] at e
      norm_num at e
    · exact neg_one_ne_gg (by decide) h
    · exact neg_one_ne_gg (by decide) h
    · exact neg_one_ne_gg (by decide) h

theorem singlet_card : singletCode.S.card = 4 := by
  simp only [singletCode]
  rw [card_insert_of_notMem (by simp [one_ne_gg]),
    card_insert_of_notMem (by simp [gg12_ne, gg13_ne]),
    card_insert_of_notMem (by simp [gg23_ne]), card_singleton]

theorem singlet_codespace : Module.finrank ℂ (codespace singletCode) = 2 := by
  have h := singletCode.finrank_eq
  rw [singlet_card] at h
  norm_num at h
  exact_mod_cast h

theorem cycle_gg (a : Fin 4) : (cycle ∘ ![a, a, 0]) = ![cycle a, cycle a, 0] := by
  funext k; fin_cases k <;> rfl

theorem singlet_cycle : CycleInvariant singletCode := by
  intro s
  simp only [singletCode, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · rw [pauliString_eq_one h]
      left
      have : (cycle ∘ (0 : Fin 3 → Fin 4)) = 0 := by funext k; simp [cycle]
      rw [this, pauliString_zero]
    all_goals exact absurd h (pauliString_ne_neg _ _)
  · rintro (h | h | h | h)
    · exact absurd h (neg_pauliString_ne_one s)
    all_goals
      rw [gg, neg_inj] at h
      rw [pauliString_inj h, cycle_gg]
      simp [cycle, gg]

/-! ### Decoding -/

/-- Operators on qubits `0, 1` that act as the identity on qubit `2`. -/
def on01 (M : M4) : Op 3 := lift (M ⊗ₖ 1)

theorem on01_add (M N : M4) : on01 (M + N) = on01 M + on01 N := by
  rw [on01, on01, on01, add_kronecker, lift_add]

theorem on01_smul (c : ℂ) (M : M4) : on01 (c • M) = c • on01 M := by
  rw [on01, on01, smul_kronecker, lift_smul]

theorem on01_neg (M : M4) : on01 (-M) = -on01 M := by
  rw [on01, on01, neg_kron, lift_neg]

theorem on01_one : on01 1 = 1 := by rw [on01, one_kronecker_one, lift_one]

theorem on01_cj (M N : M4) : cj (on01 M) (on01 N) = on01 (cj M N) := by
  rw [on01, on01, on01, lift_cj, cj_kron, cj_one_left]

theorem gg_eq (a : Fin 4) : gg a = -on01 (pauli a ⊗ₖ pauli a) := by
  rw [gg, pauliString_eq3, on01]
  rfl

/-- The code projector on qubits `0, 1`: `¼ (I - X ⊗ X - Y ⊗ Y - Z ⊗ Z)`. -/
def proj2 : M4 := (4 : ℂ)⁻¹ • (1 + (-(pauli 1 ⊗ₖ pauli 1) +
      (-(pauli 2 ⊗ₖ pauli 2) + -(pauli 3 ⊗ₖ pauli 3))))

theorem singlet_projector : projector singletCode = on01 proj2 := by
  rw [projector, singlet_card, proj2]
  simp only [singletCode]
  rw [sum_insert (by simp [one_ne_gg]), sum_insert (by simp [gg12_ne, gg13_ne]),
    sum_insert (by simp [gg23_ne]), sum_singleton]
  rw [on01_smul, on01_add, on01_add, on01_add, on01_one, on01_neg, on01_neg, on01_neg,
    ← gg_eq, ← gg_eq, ← gg_eq]
  norm_num

set_option linter.unusedSimpArgs false in
theorem decoder2_XX : cj decoder2 (pauli 1 ⊗ₖ pauli 1) = -(pauli 3 ⊗ₖ pauli 0) := by
  simp [decoder2, cj_mul, cj_cnot_pauli, cj_smul, cj_neg, cj_kron, cj_hadamard_pauli,
    cj_one_left, cj_X_pauli, cT, cS, hT, hS, xS, smul_kronecker, kronecker_smul, neg_kron, kron_neg]

set_option linter.unusedSimpArgs false in
theorem decoder2_YY : cj decoder2 (pauli 2 ⊗ₖ pauli 2) = -(pauli 3 ⊗ₖ pauli 3) := by
  simp [decoder2, cj_mul, cj_cnot_pauli, cj_smul, cj_neg, cj_kron, cj_hadamard_pauli,
    cj_one_left, cj_X_pauli, cT, cS, hT, hS, xS, smul_kronecker, kronecker_smul, neg_kron, kron_neg]

set_option linter.unusedSimpArgs false in
theorem decoder2_ZZ : cj decoder2 (pauli 3 ⊗ₖ pauli 3) = -(pauli 0 ⊗ₖ pauli 3) := by
  simp [decoder2, cj_mul, cj_cnot_pauli, cj_smul, cj_neg, cj_kron, cj_hadamard_pauli,
    cj_one_left, cj_X_pauli, cT, cS, hT, hS, xS, smul_kronecker, kronecker_smul, neg_kron, kron_neg]

set_option linter.unusedSimpArgs false in
theorem decoder2_XI : cj decoder2 (pauli 1 ⊗ₖ pauli 0) = -(pauli 3 ⊗ₖ pauli 1) := by
  simp [decoder2, cj_mul, cj_cnot_pauli, cj_smul, cj_neg, cj_kron, cj_hadamard_pauli,
    cj_one_left, cj_X_pauli, cT, cS, hT, hS, xS, smul_kronecker, kronecker_smul, neg_kron, kron_neg]

theorem decoder2_one : cj decoder2 1 = 1 := by
  rw [cj, Matrix.mul_one, mul_eq_one_comm.mp cl2_decoder2.1]

theorem ket0bra0_kron :
    (4 : ℂ)⁻¹ • (1 + (pauli 3 ⊗ₖ pauli 0 + (pauli 3 ⊗ₖ pauli 3 + pauli 0 ⊗ₖ pauli 3))) =
      ket0bra0 ⊗ₖ ket0bra0 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    (simp [pauli, σZ, ket0bra0, one_apply]; try norm_num)

theorem singlet_decodes : Decodes singletCode decoder 2 := by
  rw [Decodes, singlet_projector, decoder, proj2]
  change cj (on01 decoder2) _ = _
  rw [on01_cj, cj_smul, cj_add, cj_add, cj_add, cj_neg, cj_neg, cj_neg, decoder2_one,
    decoder2_XX, decoder2_YY, decoder2_ZZ, neg_neg, neg_neg, neg_neg, ket0bra0_kron, on01,
    tensor_eq3]
  simp

/-- `U` is entangling: it maps the one-qubit string `XII` to `-ZXI`. -/
theorem decoder_XII : decoder * pauliString ![1, 0, 0] * decoderᴴ = -pauliString ![3, 1, 0] := by
  change cj (on01 decoder2) _ = _
  have h1 : pauliString ![1, 0, 0] = on01 (pauli 1 ⊗ₖ pauli 0) := by
    rw [pauliString_eq3, on01]; rfl
  have h2 : pauliString ![3, 1, 0] = on01 (pauli 3 ⊗ₖ pauli 1) := by
    rw [pauliString_eq3, on01]; rfl
  rw [h1, h2, on01_cj, decoder2_XI, on01_neg]

/-! ### The output: every Bloch coordinate is `t` -/

theorem trace_lift (K : Matrix Idx3 Idx3 ℂ) : trace (lift K) = trace K := by
  simp only [Matrix.trace, Matrix.diag, lift, submatrix_apply]
  exact Equiv.sum_comp split3 (fun y => K y y)

theorem onQubit2_eq (A : Mat2) : onQubit 2 A = lift (1 ⊗ₖ A) := by
  rw [onQubit, tensor_eq3]
  simp

theorem trace_rho (t : ℝ) : trace (ρ t) = 1 := by
  have h := pauli_rho 0 t
  rw [show pauli 0 = 1 from rfl, Matrix.one_mul] at h
  simpa using h

theorem trace_cyc1 (Q U X : Op 3) (h : Uᴴ * Q * U = Q) :
    trace (Q * (U * X * Uᴴ)) = trace (Q * X) := by
  calc trace (Q * (U * X * Uᴴ)) = trace (Uᴴ * (Q * (U * X))) := by
        rw [Matrix.trace_mul_comm Uᴴ]; simp only [Matrix.mul_assoc]
    _ = trace (Uᴴ * Q * U * X) := by simp only [Matrix.mul_assoc]
    _ = trace (Q * X) := by rw [h]

theorem trace_cyc2 (Q Pr R : Op 3) (hc : Pr * Q = Q * Pr) (hsq : Pr * Pr = Pr) :
    trace (Q * (Pr * R * Pr)) = trace (Q * Pr * R) := by
  calc trace (Q * (Pr * R * Pr)) = trace (Pr * (Q * (Pr * R))) := by
        rw [Matrix.trace_mul_comm Pr]; simp only [Matrix.mul_assoc]
    _ = trace (Pr * Q * Pr * R) := by simp only [Matrix.mul_assoc]
    _ = trace (Q * (Pr * Pr) * R) := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = trace (Q * Pr * R) := by rw [hsq]

/-- The output of the singlet code is the free qubit, untouched: each Bloch coordinate is
exactly `t`. -/
theorem singlet_output {t : ℝ} (ht : 7 * t ^ 2 ≤ 1) (a : Fin 3) :
    trace (pauli a.succ * output singletCode decoder 2 t) = t := by
  obtain ⟨⟨p, hp, hpe⟩, -⟩ := m3_bound (by norm_num) singletCode singlet_codespace
    singlet_cycle decoder decoder_clifford 2 singlet_decodes ht
  have hUQ : decoderᴴ * onQubit 2 (pauli a.succ) * decoder = onQubit 2 (pauli a.succ) := by
    rw [onQubit2_eq, decoder, lift_conjTranspose, lift_mul, lift_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, cl2_decoder2.1]
  have hPQ : projector singletCode * onQubit 2 (pauli a.succ) =
      onQubit 2 (pauli a.succ) * projector singletCode := by
    rw [singlet_projector, onQubit2_eq, on01, lift_mul, lift_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hin : input 3 t = lift ((ρ t ⊗ₖ ρ t) ⊗ₖ ρ t) := tensor_eq3 _
  have hq : successProb singletCode t = trace (proj2 * (ρ t ⊗ₖ ρ t)) := by
    rw [successProb, singlet_projector, on01, hin, lift_mul, trace_lift, ← mul_kronecker_mul,
      trace_kronecker, Matrix.one_mul, trace_rho, mul_one]
  have hσ : trace (pauli a.succ * ρ t) = t := by
    rw [pauli_rho, if_neg (Fin.succ_ne_zero a)]
  rw [output, trace_reduced, postselected, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, trace_cyc1 _ _ _ hUQ, trace_cyc2 _ _ _ hPQ singletCode.projector_sq]
  rw [onQubit2_eq, singlet_projector, on01, hin, lift_mul, lift_mul, trace_lift,
    ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, Matrix.one_mul, Matrix.mul_one,
    hσ, ← hq, hpe, smul_eq_mul]
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

/-- **A three-qubit example.** The singlet code `{I, -XXI, -YYI, -ZZI}` with the decoder
`U = (X ⊗ X ⊗ I)(H ⊗ I ⊗ I) CNOT₀₁` and output qubit `2` meets every hypothesis of `m3_bound`.
Its stabilizer group has four elements, `U` is entangling (it maps `XII` to `-ZXI`), and each
output Bloch coordinate is exactly `t`. -/
theorem singlet_example :
    ∃ (G : Stabilizer 3) (U : Op 3) (out : Fin 3),
      Module.finrank ℂ (codespace G) = 2 ∧ CycleInvariant G ∧ IsClifford U ∧
      Decodes G U out ∧ G.S.card = 4 ∧
      U * pauliString ![1, 0, 0] * Uᴴ = -pauliString ![3, 1, 0] ∧
      ∀ t : ℝ, 7 * t ^ 2 ≤ 1 → ∀ a : Fin 3, trace (pauli a.succ * output G U out t) = t :=
  ⟨singletCode, decoder, 2, singlet_codespace, singlet_cycle, decoder_clifford, singlet_decodes,
    singlet_card, decoder_XII, fun _ ht a => singlet_output ht a⟩

end

end Bound27.Qubit
