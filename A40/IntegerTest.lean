import A40.Magic

/-!
# Removing real numbers from the test
The signs of both margins are decided by integer arithmetic, including
exact ties. The table still has to be the action of a genuine Clifford.
-/

open A40.ManyBitPauli UnsolvedTargets
namespace A40

structure Pair where
  a : ℤ
  b : ℤ
deriving Repr, DecidableEq

namespace Pair
def delta (axis success : Pair) : Pair :=
  ⟨7*axis.b-3*success.a,axis.a-3*success.b⟩

noncomputable def value (p : Pair) : ℝ := p.a + p.b*Real.sqrt 7

def positive (p : Pair) : Bool :=
  if 0 ≤ p.b then decide (0 < p.a ∨ p.a^2 < 7*p.b^2)
  else decide (0 < p.a ∧ 7*p.b^2 < p.a^2)

theorem positive_iff (p : Pair) : p.positive = true ↔ 0 < p.value := by
  have sq : ((p.b : ℝ)*Real.sqrt 7)^2 = 7*(p.b:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]; ring
  rw [positive,value]
  split
  next h =>
    have hb : 0 ≤ (p.b:ℝ)*Real.sqrt 7 :=
      mul_nonneg (by exact_mod_cast h) (by positivity)
    rw [decide_eq_true_eq]
    by_cases ha : 0 < p.a
    · have ha' : 0 < (p.a:ℝ) := by exact_mod_cast ha
      exact iff_of_true (Or.inl ha) (by linarith)
    rw [or_iff_right ha]
    have ha' : (p.a:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt ha
    rw [add_comm, ← neg_lt_iff_pos_add, ← sq_lt_sq₀ (neg_nonneg.mpr ha') hb, neg_sq, sq]
    norm_cast
  next h =>
    have hb : (p.b:ℝ)*Real.sqrt 7 < 0 :=
      mul_neg_of_neg_of_pos (by exact_mod_cast lt_of_not_ge h) (by positivity)
    rw [decide_eq_true_eq]
    by_cases ha : 0 < p.a
    · have ha' : 0 < (p.a:ℝ) := by exact_mod_cast ha
      rw [and_iff_right ha, ← neg_lt_iff_pos_add,
        ← sq_lt_sq₀ (neg_nonneg.mpr hb.le) ha'.le, neg_sq, sq]
      norm_cast
    have ha' : (p.a:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt ha
    exact iff_of_false (fun e => ha e.1) (by linarith)

theorem value_delta (x y : Pair) : (delta x y).value =
    Real.sqrt 7 * x.value - 3 * y.value := by
  simp only [value,delta]
  push_cast
  linear_combination -(x.b:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)

end Pair

def term : ℕ → ℤ → Pair
| 0,c => ⟨c,0⟩
| n+1,c => let p := term n c; ⟨7*p.b,p.a⟩

theorem value_term (n : ℕ) (c : ℤ) : (term n c).value = Real.sqrt 7 ^ n * c := by
  induction n with
  | zero => simp [Pair.value,term]
  | succ n ih =>
    rw [pow_succ',mul_assoc,← ih]
    simp only [term,Pair.value]
    push_cast
    linear_combination -((term n c).b:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)

variable {m : ℕ}
def count (D : Action (m+1)) (k : Bool) : Pair :=
  let f := fun s => term (m+1-weight s) (coeff D k s)
  ⟨∑ s, (f s).a, ∑ s, (f s).b⟩

theorem count_correct (D : Action (m+1)) (k : Bool) :
    (count D k).value = tally D k := by
  rw [Pair.value,count,tally]
  simp only [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => value_term _ _

def pass (axis success : Pair) := success.positive && (Pair.delta axis success).positive

theorem pass_iff (D : Action (m+1)) :
    pass (count D true) (count D false) = true ↔ wins D := by
  simp only [pass, Bool.and_eq_true, Pair.positive_iff, Pair.value_delta,
    count_correct, sub_pos, wins]

theorem integer_criterion :
    magicStateThreshold ↔ ∃ m, ∃ U : Register (m+1),
      Magic.clifford U ∧ ∃ D : Action (m+1), D.agrees U ∧
        pass (count D true) (count D false) = true := by
  simp only [pass_iff, target_iff]

#print axioms integer_criterion
end A40
