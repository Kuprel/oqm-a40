import Bound27.Qubit.Strings

/-!
# The partial trace

`trace_reduced`: `tr(A · Tr_{others} M) = tr((A on qubit k) · M)`. So a Bloch coordinate
of the reduced output state is the expectation of the Pauli on the output qubit.
-/

namespace Bound27.Qubit
open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- A bit string is its bit at `k` together with the string with `0` at `k`. -/
def splitAt (k : Fin n) : Fin 2 × {x : Fin n → Fin 2 // x k = 0} ≃ (Fin n → Fin 2) where
  toFun p := Function.update p.2.val k p.1
  invFun z := (z k, ⟨Function.update z k 0, by simp⟩)
  left_inv p := by
    obtain ⟨a, x, hx⟩ := p
    refine Prod.ext (by simp) (Subtype.ext ?_)
    simp only [Function.update_idem]
    rw [← hx, Function.update_eq_self]
  right_inv z := by simp

theorem onQubit_split (k : Fin n) (A : Mat2) (a b : Fin 2)
    (x x' : {x : Fin n → Fin 2 // x k = 0}) :
    onQubit k A (splitAt k (a, x)) (splitAt k (b, x')) = if x = x' then A a b else 0 := by
  simp only [onQubit, tensor_apply, splitAt, Equiv.coe_fn_mk]
  rw [Fintype.prod_eq_mul_prod_compl k]
  simp only [if_pos rfl, Function.update_self]
  have hrest : ∀ j ∈ ({k}ᶜ : Finset (Fin n)),
      (if j = k then A else 1) (Function.update x.val k a j) (Function.update x'.val k b j) =
        if x.val j = x'.val j then 1 else 0 := by
    intro j hj
    have hjk : j ≠ k := by simpa using hj
    rw [if_neg hjk, Function.update_of_ne hjk, Function.update_of_ne hjk, one_apply]
  rw [prod_congr rfl hrest]
  by_cases hxx : x = x'
  · subst hxx
    simp
  · rw [if_neg hxx]
    have : ∃ j, x.val j ≠ x'.val j := by
      by_contra h
      exact hxx (Subtype.ext (funext fun j => not_not.mp (fun hj => h ⟨j, hj⟩)))
    obtain ⟨j, hj⟩ := this
    have hjk : j ≠ k := by
      intro e; subst e; exact hj (x.property.trans x'.property.symm)
    rw [prod_eq_zero (i := j) (by simpa using hjk) (by rw [if_neg hj]), mul_zero]

/-- **The partial trace.** -/
theorem trace_reduced (k : Fin n) (A : Mat2) (M : Op n) :
    trace (A * reduced k M) = trace (onQubit k A * M) := by
  have hR : ∀ a b : Fin 2, reduced k M a b =
      ∑ x : {x : Fin n → Fin 2 // x k = 0}, M (splitAt k (a, x)) (splitAt k (b, x)) := by
    intro a b
    simp only [reduced, Matrix.of_apply, splitAt, Equiv.coe_fn_mk]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  -- the left side
  have lhs : trace (A * reduced k M) = ∑ a : Fin 2, ∑ b : Fin 2,
      ∑ x : {x : Fin n → Fin 2 // x k = 0}, A a b * M (splitAt k (b, x)) (splitAt k (a, x)) := by
    simp only [Matrix.trace, Matrix.diag, mul_apply, hR, mul_sum]
  -- the right side
  have rhs : trace (onQubit k A * M) = ∑ a : Fin 2, ∑ b : Fin 2,
      ∑ x : {x : Fin n → Fin 2 // x k = 0}, A a b * M (splitAt k (b, x)) (splitAt k (a, x)) := by
    set e := splitAt k
    calc trace (onQubit k A * M)
        = ∑ z, ∑ w, onQubit k A z w * M w z := by
          simp only [Matrix.trace, Matrix.diag, mul_apply]
      _ = ∑ p, ∑ p', onQubit k A (e p) (e p') * M (e p') (e p) := by
          rw [← e.sum_comp]
          refine sum_congr rfl fun p _ => ?_
          rw [← e.sum_comp]
      _ = ∑ a : Fin 2, ∑ x : {x : Fin n → Fin 2 // x k = 0}, ∑ b : Fin 2,
            ∑ x' : {x : Fin n → Fin 2 // x k = 0},
            onQubit k A (e (a, x)) (e (b, x')) * M (e (b, x')) (e (a, x)) := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ a : Fin 2, ∑ x : {x : Fin n → Fin 2 // x k = 0}, ∑ b : Fin 2,
            A a b * M (e (b, x)) (e (a, x)) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
          simp only [e, onQubit_split, ite_mul, zero_mul]
          rw [Fintype.sum_ite_eq]
      _ = _ := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
  rw [lhs, rhs]

end

end Bound27.Qubit
