import Bound27.MacWilliams

/-!
# Pure T-state tests

For an isotropic code `C` and a grouping `g : ι → Fin b`, the signed split
enumerator weighted by binary Krawtchouk numbers is nonnegative. It is the sum
of the diagonal entries `diagonal C S` of the code projector over the sets `S`
that meet group `i` in `j i` sites, and each diagonal entry is nonnegative.

The counting lemma `sum_splitSets_prod_ite` comes from `MacWilliams.lean`.
-/

namespace Bound27
open Theory.HermitianCode Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι} {b : ℕ}

/-- The diagonal entries of the code projector are nonnegative. -/
theorem diagonal_nonneg (h : Isotropic C) (S : Finset ι) : 0 ≤ diagonal C S := by
  have hl : 0 ≤ ∑ R, (2:ℤ)^R.card * (project C R S).norm :=
    sum_nonneg fun R _ => mul_nonneg (by positivity) (Theory.HermitianCode.norm_nonneg _)
  have hs := scale_pos C
  rw [h.gram_norm S, ← mul_assoc] at hl
  exact nonneg_of_mul_nonneg_right hl (by positivity)

omit [DecidableEq ι] in
/-- The value of an even-weight word, written as an integer. -/
theorem wordValue_even (x : ι → Letter) (he : 2 * (weight x / 2) = weight x) :
    wordValue x =
      (((-1:ℤ) ^ (weight x / 2) * 3 ^ (Fintype.card ι - weight x / 2) : ℤ) : Eis) := by
  have hl := weight_le x
  rw [value_weight x he.symm]
  push_cast
  rw [show Fintype.card ι - weight x / 2 = weight x / 2 + (Fintype.card ι - 2 * (weight x / 2))
    by omega, pow_add, neg_pow]
  ring

/-- The product of binary Krawtchouk numbers as a signed count of split sets. -/
theorem kraw_split (x : ι → Letter) (g : ι → Fin b) (j : Fin b → ℕ) :
    ∏ i, kraw (group g i).card (profile g x i) (j i) =
      ∑ S ∈ splitSets g j, (-1:ℤ) ^ (S ∩ supp x).card := by
  have e : ∀ S : Finset ι,
      (-1:ℤ) ^ (S ∩ supp x).card = ∏ k ∈ S, (if x k ≠ 0 then -1 else 1) := by
    intro S
    rw [← prod_filter, prod_const]
    congr 2
    ext k
    simp
  rw [sum_congr rfl fun S _ => e S, sum_splitSets_prod_ite g j (fun k => x k ≠ 0) (-1 : ℤ) 1]
  simp only [one_pow, mul_one]
  rfl

/-- **Pure T-state tests**: the split Krawtchouk transform of the signed
enumerator of an isotropic code is nonnegative. Any `Fintype C` instance may be
used (for instance the classical one). -/
theorem split_positive [Fintype C] (h : Isotropic C) (g : ι → Fin b) (j : Fin b → ℕ) :
    0 ≤ ∑ x : C, (-1 : ℤ) ^ (weight x.val / 2) * 3 ^ (Fintype.card ι - weight x.val / 2)
          * ∏ i, kraw (group g i).card (profile g x.val i) (j i) := by
  have hd : ∀ S : Finset ι, diagonal C S =
      ∑ x : C, (-1 : ℤ) ^ (weight x.val / 2) * 3 ^ (Fintype.card ι - weight x.val / 2)
        * (-1) ^ (S ∩ supp x.val).card := by
    intro S
    have hp : project C S S =
        ((∑ x : C, (-1 : ℤ) ^ (weight x.val / 2) * 3 ^ (Fintype.card ι - weight x.val / 2)
          * (-1) ^ (S ∩ supp x.val).card : ℤ) : Eis) := by
      rw [project, Int.cast_sum]
      refine sum_congr (by congr 1; exact Subsingleton.elim _ _) fun x _ => ?_
      rw [tensor_diag, wordValue_even x.val (even_weight h x)]
      push_cast
      ring
    rw [diagonal, hp, QuadraticAlgebra.re_intCast, Int.cast_id]
  calc
    (0:ℤ) ≤ ∑ S ∈ splitSets g j, diagonal C S := sum_nonneg fun S _ => diagonal_nonneg h S
    _ = _ := by
      simp only [hd, kraw_split, mul_sum]
      exact sum_comm

end Bound27
