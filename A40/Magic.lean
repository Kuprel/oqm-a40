import A40.Target

/-!
# A signed Pauli test for the five-qubit threshold

The target in UnsolvedTargets asks for one successful branch, allowing
arbitrary input size. Here the trace test is expressed on Pauli words,
so an individual Clifford has a certificate in ℤ[√7].
-/

open A40 A40.ManyBitPauli A40.Pauli
open Matrix UnsolvedTargets
namespace A40
noncomputable section

def t : ℝ := 1 / Real.sqrt 7
def input (n : ℕ) : Register n := piKron fun _ => Qubit.ρ t t t
def axis := Qubit.σx + Qubit.σy + Qubit.σz
variable {n m : ℕ}

theorem single (a : Fin 4) :
    (Qubit.ρ t t t * pauli4 a).trace = if a = 0 then 1 else (t : ℂ) := by
  fin_cases a <;>
    norm_num [Qubit.ρ, pauli4, Qubit.σx, Qubit.σy, Qubit.σz,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf; simp [Complex.I_sq]

def weight (s : Labels n) := (Finset.univ.filter fun i => s i ≠ 0).card

theorem moment (s : Labels n) :
    (input n * pauliString s).trace = (t : ℂ) ^ weight s := by
  rw [input, pauliString, piKron_mul, piKron_trace]
  simp_rw [single]
  rw [weight, ← Finset.prod_const, Finset.prod_filter]
  simp

def keep (i : Fin 2) : Bits (m+1) := fun j => if j = 0 then i else 0

def block (M : Register (m+1)) : BitMat := M.submatrix keep keep

def readout (s : Labels (m+1)) : ℂ :=
  ∏ i : Fin (m+1), if i = 0 then 1 else pauli4 (s i) 0 0

theorem on_word (s : Labels (m+1)) :
    block (pauliString s) = readout s • pauli4 (s 0) := by
  ext a b
  simp only [block, submatrix_apply, pauliString, piKron_apply, readout, Matrix.smul_apply, smul_eq_mul]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [keep,mul_comm]

theorem read_real (s : Labels (m+1)) : readout s = 0 ∨ readout s = 1 := by
  by_cases h : ∃ i : Fin (m+1), i ≠ 0 ∧ pauli4 (s i) 0 0 = 0
  · obtain ⟨i,hi,he⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi,he]))
  right
  refine Finset.prod_eq_one fun i _ => ?_
  split
  · rfl
  next hi =>
    have h' : pauli4 (s i) 0 0 ≠ 0 := fun he => h ⟨i,hi,he⟩
    generalize s i = x at *
    fin_cases x <;> simp [pauli4,Qubit.σx,Qubit.σy,Qubit.σz] at *

def probe (B : BitMat) (M : Register (m+1)) : ℂ := (B * block M).trace

theorem sub_sum {ι : Type} [Fintype ι] (f : ι → Register (m+1)) :
    (∑ i, f i).submatrix keep keep = ∑ i, (f i).submatrix keep keep := by
  ext i j
  simp [Matrix.sum_apply]

theorem sub_scale (M : Register (m+1)) (x : ℂ) :
    (x • M).submatrix keep keep = x • M.submatrix keep keep := by
  rfl

theorem linear (B : BitMat) (U : Register (m+1)) :
    (B * Magic.accepted U).trace =
      ∑ s : Labels (m+1), ((t : ℂ)^weight s / 2^(m+1)) *
          probe B (U * pauliString s * Uᴴ) := by
  change (B * block (U * input (m+1) * Uᴴ)).trace = _
  rw [expand (input (m+1))]
  simp only [synth, LinearMap.coe_mk, AddHom.coe_mk, moment, Finset.sum_mul, Finset.mul_sum,
     Matrix.mul_smul, Matrix.smul_mul, block, sub_sum, sub_scale,
     Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, probe]

/-- Signed forward action of a candidate decoder. -/
structure Action (n : ℕ) where
  image : Labels n → Labels n
  minus : Labels n → Bool

def Action.agrees (D : Action n) (U : Register n) : Prop :=
  ∀ s, U * pauliString s * Uᴴ =
    if D.minus s then -pauliString (D.image s) else pauliString (D.image s)

theorem has_action {U : Register n} (hu : Magic.clifford U) :
    ∃ D : Action n, D.agrees U := by
  choose r hr using hu.2.2
  classical
  refine ⟨⟨r,fun s => decide (U * pauliString s * Uᴴ ≠ pauliString (r s))⟩,fun s => ?_⟩
  by_cases h : U * pauliString s * Uᴴ = pauliString (r s)
  · simp [h]
  · simpa [h] using (hr s).resolve_left h

def test (axisTest : Bool) : BitMat := if axisTest then axis else 1

theorem pauli_seen (k : Bool) (i : Fin 4) :
    (test k * pauli4 i).trace = if (decide (i ≠ 0)) = k then 2 else 0 := by
  cases k <;> fin_cases i <;>
    norm_num [test,axis,pauli4,Qubit.σx,Qubit.σy,Qubit.σz,
      Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf
  simp [Complex.I_sq]

def hits (s : Labels (m+1)) : Prop := ∀ i, i ≠ 0 → s i = 0 ∨ s i = 3

theorem read_iff (s : Labels (m+1)) : readout s = 1 ↔ hits s := by
  constructor
  · intro he i hi
    by_contra h
    have hz : (if i = 0 then 1 else pauli4 (s i) 0 0) = 0 := by
      rw [if_neg hi]
      generalize s i = a at *
      fin_cases a <;> simp [pauli4,Qubit.σx,Qubit.σy,Qubit.σz] at *
    have : readout s = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    exact one_ne_zero (he.symm.trans this)
  · intro h
    refine Finset.prod_eq_one fun i _ => ?_
    split
    · rfl
    next hi => rcases h i hi with h'|h' <;> simp [h',pauli4,Qubit.σz]

instance (s : Labels (m+1)) : Decidable (hits s) := by
  unfold hits
  infer_instance

def coeff (D : Action (m+1)) (k : Bool) (s : Labels (m+1)) : ℤ :=
  if hits (D.image s) ∧ decide (D.image s 0 ≠ 0) = k then
    if D.minus s then -1 else 1
  else 0

theorem on_probe {D : Action (m+1)} {U : Register (m+1)} (h : D.agrees U)
    (k : Bool) (s : Labels (m+1)) :
    probe (test k) (U * pauliString s * Uᴴ) = 2 * (coeff D k s : ℂ) := by
  have neg (M : Register (m+1)) : block (-M) = -block M := rfl
  rw [probe,h s, coeff]
  classical
  simp only [← read_iff]
  cases he : D.minus s <;> rcases read_real (D.image s) with hs|hs <;>
    simp [neg, on_word, hs, pauli_seen]
  split <;> simp_all

def tally (D : Action (m+1)) (k : Bool) : ℝ :=
  ∑ s : Labels (m+1), (Real.sqrt 7)^(m+1-weight s) * (coeff D k s : ℝ)

theorem weight_le (s : Labels n) : weight s ≤ n := by
  simpa [weight] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => s i ≠ 0))

theorem scale_moment (s : Labels (m+1)) (a : ℤ) :
    (2^m * (Real.sqrt 7)^(m+1)) *
       (((t : ℂ)^weight s / 2^(m+1)) * (2 * (a : ℂ))).re =
      (Real.sqrt 7)^(m+1-weight s) * (a : ℝ) := by
  have eq : ((t : ℂ)^weight s / 2^(m+1)) * (2 * (a : ℂ)) =
      (((t^weight s / 2^(m+1)) * (2 * (a : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [eq, Complex.ofReal_re, t, div_pow, one_pow, pow_sub₀ _ (by positivity) (weight_le s)]
  rw [pow_succ (2:ℝ) m]
  field_simp

theorem scaled {D : Action (m+1)} {U : Register (m+1)} (h : D.agrees U) (k : Bool) :
    (2^m * (Real.sqrt 7)^(m+1)) * (test k * Magic.accepted U).trace.re = tally D k := by
  rw [linear, Complex.re_sum, Finset.mul_sum, tally]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [on_probe h]
  exact scale_moment s _

def improves {m : ℕ} (U : Register (m+1)) : Prop :=
  0 < (Magic.accepted U).trace.re ∧
  3 * (Magic.accepted U).trace.re < Real.sqrt 7 * (axis * Magic.accepted U).trace.re

def wins (D : Action (m+1)) : Prop :=
  0 < tally D false ∧ 3 * tally D false < Real.sqrt 7 * tally D true

theorem exact_test {D : Action (m+1)} {U : Register (m+1)} (h : D.agrees U) :
    improves U ↔ wins D := by
  have pos : 0 < (2:ℝ)^m * (Real.sqrt 7)^(m+1) := by positivity
  rw [wins, ← scaled h false, ← scaled h true, improves]
  simp only [test, Bool.false_eq_true, if_false, if_true, one_mul]
  rw [mul_pos_iff_of_pos_left pos, mul_left_comm (3:ℝ), mul_left_comm (Real.sqrt 7)
    ((2:ℝ)^m * _), mul_lt_mul_iff_right₀ pos]

theorem target_iff :
    magicStateThreshold ↔ ∃ m, ∃ U : Register (m+1),
      Magic.clifford U ∧ ∃ D : Action (m+1), D.agrees U ∧ wins D := by
  constructor
  · rintro ⟨m,U,hu,hw⟩
    obtain ⟨D,h⟩ := has_action hu
    exact ⟨m,U,hu,D,h,(exact_test h).mp hw⟩
  · rintro ⟨m,U,hu,D,h,hw⟩
    exact ⟨m,U,hu,(exact_test h).mpr hw⟩

#print axioms target_iff
end
end A40
