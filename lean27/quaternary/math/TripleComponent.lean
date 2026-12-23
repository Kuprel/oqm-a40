import math.CodeDiagonals

/-!
# The first nonconstant component of the projected column

Rotation of all letters makes the entries vanish outside weights divisible
by three. On the support of a word of weight four or six the only possible
nonconstant contributions come from triples and the full support.
-/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Code ι)

theorem column_zero (S : Finset ι) (h : S.card % 3 ≠ 0) : project C S ∅ = 0 := by
  let r : C ≃ₗ[Letter] C := LinearEquiv.smulOfNeZero Letter C rot rot_ne
  have he : project C S ∅ = (ζ^2)^S.card * project C S ∅ := by
    rw [project,mul_sum]
    refine Fintype.sum_equiv r.toEquiv.symm _ _ ?_
    intro c
    obtain ⟨x,rfl⟩ := r.surjective c
    rw [show r.toEquiv.symm (r x) = x from r.symm_apply_apply x]
    exact tensor_rot x.val _
  have ne : (ζ^2)^S.card ≠ 1 := by
    rw [← Nat.mod_add_div S.card 3,pow_add,pow_mul,
      show (ζ^2)^3 = 1 by decide +kernel,one_pow,mul_one]
    rcases show S.card%3 = 1 ∨ S.card%3 = 2 by omega with e|e <;>
      rw [e] <;> decide +kernel
  by_contra hn
  exact ne (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))

abbrev triples (ι : Type*) [Fintype ι] := (univ : Finset ι).powersetCard 3

def onTriples (x : ι → Letter) : Eis :=
  ∑ T ∈ triples ι, phase x T * project C T ∅

def onSupport (x : ι → Letter) : Eis := phase x (supp x) * project C (supp x) ∅

def sectionSum (x : ι → Letter) (z : Eis) : Eis :=
  ∑ T, z^T.card * (phase x T * project C T ∅)

theorem short_section {x : ι → Letter} (hx : weight x = 4 ∨ weight x = 6) (z : Eis) :
    sectionSum C x z = project C ∅ ∅ + z^3 * onTriples C x +
      z^(weight x) * onSupport C x := by
  have hd : (supp x).card = 4 ∨ (supp x).card = 6 := hx
  have h3 : (univ.filter fun T : Finset ι => T.card = 3) = triples ι := by
    ext T
    simp [triples]
  have split (T : Finset ι) :
      z^T.card * (phase x T * project C T ∅) =
      (if T = ∅ then project C ∅ ∅ else 0) +
      (if T.card = 3 then z^3 * (phase x T * project C T ∅) else 0) +
      (if T = supp x then z^(weight x) * onSupport C x else 0) := by
    have ne : supp x ≠ ∅ := by exact fun e => by have := card_eq_zero.mpr e; omega
    by_cases he : T = ∅
    · subst T
      simp [ne.symm,phase]
    by_cases full : T = supp x
    · subst T
      rw [if_neg he,if_neg (by omega : (supp x).card ≠ 3),if_pos rfl,zero_add,zero_add]
      rfl
    by_cases ht : T.card = 3
    · simp [he,ht,full]
    simp only [if_neg he,if_neg full,if_neg ht,add_zero]
    by_cases sub : T ⊆ supp x
    · have lt := card_lt_card (show T ⊂ supp x from ⟨sub,fun rev => full (Subset.antisymm sub rev)⟩)
      have hp := mt card_eq_zero.mp he
      rw [column_zero C T (by omega),mul_zero,mul_zero]
    · rw [phase_zero sub,zero_mul,mul_zero]
  have one (S : Finset ι) : univ.filter (fun T => T = S) = {S} := by ext; simp
  simp only [sectionSum,split,sum_add_distrib,← sum_filter,h3,one,sum_singleton]
  simp [onTriples,← mul_sum]

variable {C}

theorem Isotropic.first_section (h : Isotropic C) {x : ι → Letter} (hx : x ∈ C) :
    wordValue x * sectionSum C x 2 = 3^Fintype.card ι * project C ∅ ∅ := by
  rw [← h.fixed hx]
  simp only [sectionSum,tensor_empty,mul_sum,mul_assoc]

theorem Isotropic.last_section (h : Isotropic C) {x : ι → Letter} (hx : x ∈ C) :
    wordValue x * sectionSum C x (-1) = 3^Fintype.card ι * onSupport C x := by
  rw [onSupport,mul_left_comm,← h.fixed hx,sectionSum,mul_sum,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_assoc (phase _ _),tensor_supp]
  ring

end
end Theory.HermitianCode
