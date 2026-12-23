import Bound27.Positivity
import Bound27.Link

/-!
# Scalar lemmas for `Factor.lean`

* `diagonal_eq`: a diagonal entry of the code projector as a signed sum over the code.
* `sum_subsets_sign`: `∑_S q^{|S|} (1-q)^{n-|S|} (-1)^{|S ∩ T|} = (1-2q)^{|T|}`.
* `bern_term`: the Bernstein expansion of one monomial (a copy of the private
  `term` of `Interval.lean`).
-/

namespace Bound27
open Theory.HermitianCode Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

/-- A diagonal entry of the code projector as a signed sum (from `split_positive`). -/
theorem diagonal_eq [Fintype C] (h : Isotropic C) (S : Finset ι) : diagonal C S =
    ∑ x : C, (-1 : ℤ) ^ (weight x.val / 2) * 3 ^ (Fintype.card ι - weight x.val / 2)
      * (-1) ^ (S ∩ supp x.val).card := by
  have hp : project C S S =
      ((∑ x : C, (-1 : ℤ) ^ (weight x.val / 2) * 3 ^ (Fintype.card ι - weight x.val / 2)
        * (-1) ^ (S ∩ supp x.val).card : ℤ) : Eis) := by
    rw [project, Int.cast_sum]
    refine sum_congr (by congr 1; exact Subsingleton.elim _ _) fun x _ => ?_
    rw [tensor_diag, wordValue_even x.val (even_weight h x)]
    push_cast
    ring
  rw [diagonal, hp, QuadraticAlgebra.re_intCast, Int.cast_id]

/-- The binomial average of a sign character. -/
theorem sum_subsets_sign (T : Finset ι) (q : ℝ) :
    ∑ S : Finset ι, q ^ S.card * (1 - q) ^ (Fintype.card ι - S.card) * (-1 : ℝ) ^ (S ∩ T).card
      = (1 - 2 * q) ^ T.card := by
  have h := Finset.prod_add (fun i => q * (if i ∈ T then (-1 : ℝ) else 1)) (fun _ => 1 - q)
    (univ : Finset ι)
  have lhs : ∏ i, (q * (if i ∈ T then (-1 : ℝ) else 1) + (1 - q)) = (1 - 2 * q) ^ T.card := by
    have e : ∀ i, q * (if i ∈ T then (-1 : ℝ) else 1) + (1 - q)
        = if i ∈ T then 1 - 2 * q else 1 := fun i => by split_ifs <;> ring
    simp only [e]
    rw [Finset.prod_ite_mem, univ_inter, prod_const]
  rw [lhs, powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_const, prod_const, Finset.prod_ite_mem, prod_const,
    Finset.card_univ_sdiff]
  ring

/-- Bernstein expansion of `a x^j` (the private `term` of `Interval.lean`). -/
theorem bern_term (m j : ℕ) (hj : j ≤ m) (a x : ℝ) :
    (∑ k ∈ range (m+1), (if j ≤ k then a * (m-j).choose (k-j) else 0) *
      x^k * (1-x)^(m-k)) = a*x^j := by
  rw [show m+1 = j + (m-j+1) by omega, sum_range_add]
  have zero : (∑ k ∈ range j, (if j ≤ k then a * (m-j).choose (k-j) else 0) *
      x^k * (1-x)^(m-k)) = 0 := by
    exact sum_eq_zero fun k hk => by simp [not_le.mpr (mem_range.mp hk)]
  rw [zero, zero_add]
  calc
    _ = a*x^j * (x+(1-x))^(m-j) := by
      rw [add_pow, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [if_pos (Nat.le_add_right j i), Nat.add_sub_cancel_left, pow_add,
        ← Nat.sub_sub]
      ring
    _ = _ := by rw [show x+(1-x) = 1 by ring, one_pow, mul_one]

omit [DecidableEq ι] in
/-- A word vanishing at `r` has weight below the length. -/
theorem weight_lt_of_zero (x : ι → Letter) (r : ι) (hr : x r = 0) :
    weight x + 1 ≤ Fintype.card ι := by
  classical
  unfold weight
  have hsub : (univ.filter fun i => x i ≠ 0) ⊆ univ.erase r := fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi
    exact mem_erase.mpr ⟨fun h => hi (h ▸ hr), mem_univ _⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ] at h1
  have h2 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

omit [DecidableEq ι] in
/-- A word not vanishing at `r` has positive weight. -/
theorem weight_pos_of_ne (x : ι → Letter) (r : ι) (hr : x r ≠ 0) : 0 < weight x := by
  unfold weight
  exact Finset.card_pos.mpr ⟨r, by simp [hr]⟩

end Bound27
