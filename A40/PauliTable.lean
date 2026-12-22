import A40.IntegerTest

/-!
# Finite multiplication law

A table records images of Hermitian Pauli words, with signs. It respects
multiplication when it preserves both the unsigned product and the power
of i. The label convention is 0 = I, 1 = X, 2 = Y, 3 = Z.
-/

open A40 A40.ManyBitPauli A40.Pauli
open Matrix UnsolvedTargets
open scoped Fin.CommRing
namespace A40
variable {n : ℕ}

def plusDigit : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]]

def exponent : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,0,0,0],![0,0,1,3],![0,3,0,1],![0,1,3,0]]

def join (s r : Labels n) : Labels n := fun i => plusDigit (s i) (r i)

def twist (s r : Labels n) : Fin 4 := ∑ i, exponent (s i) (r i)

def signBit (b : Bool) : Fin 4 := if b then 2 else 0

def Action.law (D : Action n) : Prop :=
  D.image 0 = 0 ∧ D.minus 0 = false ∧
  ∀ s r, D.image (join s r) = join (D.image s) (D.image r) ∧
    twist s r + signBit (D.minus (join s r)) =
      signBit (D.minus s) + signBit (D.minus r) + twist (D.image s) (D.image r)

instance (D : Action n) : Decidable D.law := by unfold Action.law; infer_instance

noncomputable section

def unitPhase : Fin 4 → ℂ := ![1,Complex.I,-1,-Complex.I]

@[simp] theorem unitPhase_zero : unitPhase 0 = 1 := rfl

theorem unitPhase_add (u v : Fin 4) :
    unitPhase (u+v) = unitPhase u * unitPhase v := by
  fin_cases u <;> fin_cases v <;> norm_num [unitPhase, Complex.I_mul_I] <;> rfl

theorem unitPhase_sum {ι : Type} [Fintype ι] (u : ι → Fin 4) :
    unitPhase (∑ i, u i) = ∏ i, unitPhase (u i) := by
  classical
  generalize (Finset.univ : Finset ι) = A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, unitPhase_add, ih]

theorem unitPhase_inj : Function.Injective unitPhase := by
  intro u v he
  have a := congrArg Complex.re he
  have b := congrArg Complex.im he
  fin_cases u <;> fin_cases v <;> (first | rfl | simp [unitPhase] at a b) <;> linarith

@[simp] theorem unitPhase_ne (u : Fin 4) : unitPhase u ≠ 0 := by
  fin_cases u <;> simp [unitPhase]

private theorem secondPair {α : Type} (a b c d : α) :
    ![a,b,c,d] (2:Fin 4) = c := rfl
private theorem lastPair {α : Type} (a b c d : α) :
    ![a,b,c,d] (3:Fin 4) = d := rfl

theorem digit_mul (u v : Fin 4) :
    pauli4 u * pauli4 v = unitPhase (exponent u v) • pauli4 (plusDigit u v) := by
  fin_cases u <;> fin_cases v <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli4, Qubit.σx, Qubit.σy, Qubit.σz, unitPhase, exponent, plusDigit,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I,
      secondPair, lastPair]

theorem words_mul (s r : Labels n) :
    pauliString s * pauliString r = unitPhase (twist s r) • pauliString (join s r) := by
  rw [pauliString, pauliString, piKron_mul]
  ext i j
  simp only [piKron_apply, digit_mul, Matrix.smul_apply, smul_eq_mul, pauliString,
    Finset.prod_mul_distrib, twist, unitPhase_sum, join]

theorem join_left (s r : Labels n) : join s (join s r) = r := by
  funext i
  simp only [join]
  generalize s i = a
  generalize r i = b
  fin_cases a <;> fin_cases b <;> rfl

def translate (s : Labels n) : Equiv.Perm (Labels n) :=
  ⟨join s, join s, join_left s, join_left s⟩

theorem word_unique {u v : Fin 4} {s r : Labels n}
    (h : unitPhase u • pauliString s = unitPhase v • pauliString r) :
    s = r ∧ u = v := by
  have he := congrArg (fun M : Register n => (M * pauliString s).trace) h
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliString_mul,
    if_true] at he
  split at he
  next hrs =>
    exact ⟨hrs.symm,unitPhase_inj (mul_right_cancel₀ (show (2:ℂ)^n ≠ 0 by simp) he)⟩
  next => simp at he

def Action.word (D : Action n) (s : Labels n) : Register n :=
  unitPhase (signBit (D.minus s)) • pauliString (D.image s)

theorem Action.word_eq (D : Action n) (s : Labels n) :
    D.word s = if D.minus s then -pauliString (D.image s) else pauliString (D.image s) := by
  cases h : D.minus s <;> simp [Action.word,signBit,h,unitPhase]

theorem Action.word_star (D : Action n) (s : Labels n) :
    (D.word s)ᴴ = D.word s := by
  rw [D.word_eq]
  split <;> simp [(string_hermitian _).eq]

theorem Action.agrees_word {D : Action n} {U : Register n} :
    D.agrees U ↔ ∀ s, U * pauliString s * Uᴴ = D.word s := by
  simp only [Action.agrees, Action.word_eq]

theorem Action.word_mul_iff (D : Action n) (s r : Labels n) :
    D.word s * D.word r = unitPhase (twist s r) • D.word (join s r) ↔
    D.image (join s r) = join (D.image s) (D.image r) ∧
      twist s r + signBit (D.minus (join s r)) =
        signBit (D.minus s) + signBit (D.minus r) + twist (D.image s) (D.image r) := by
  unfold Action.word
  rw [Matrix.smul_mul, Matrix.mul_smul, words_mul, smul_smul, smul_smul,
    smul_smul, ← unitPhase_add, ← unitPhase_add, ← unitPhase_add]
  exact ⟨fun he => word_unique he.symm, fun ⟨a,b⟩ => by rw [a,b]⟩

theorem Action.law_of_agrees {D : Action n} {U : Register n} (h : D.agrees U)
    (hu : Magic.clifford U) : D.law := by
  have h' := Action.agrees_word.mp h
  have hzero : D.word 0 = unitPhase 0 • pauliString 0 := by
    rw [← h' 0, string_zero, mul_one, hu.2.1, unitPhase_zero, one_smul]
  obtain ⟨hs,ht⟩ := word_unique hzero
  refine ⟨hs,?_,fun s r => (D.word_mul_iff s r).mp ?_⟩
  · cases he : D.minus 0 <;> simp [he, signBit] at ht ⊢
  rw [← h', ← h', ← h']
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hu.1, one_mul]
  rw [← Matrix.mul_assoc (pauliString s), words_mul, Matrix.smul_mul, Matrix.mul_smul]

end
end A40
