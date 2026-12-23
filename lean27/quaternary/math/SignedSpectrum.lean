import math.PairingNorm

/-!
# The signed value of the weight distribution

The list in `HasSpectrum` gives the counts in weights 0, 2, 4, …
Every word in a Hermitian self-orthogonal code has even weight.
-/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] {m : ℕ} {C : Code ι}

def weight (x : ι → Letter) := (univ.filter fun i => x i ≠ 0).card
def count (C : Code ι) (w : ℕ) := (univ.filter fun x : C => weight x.val = w).card

def HasSpectrum (C : Code ι) (A : List ℕ) : Prop :=
  ∀ j, count C (2*j) = A[j]?.getD 0

/-- The ordinary enumerator evaluated at `i/√3`, scaled by `3^n`. -/
def signedSum (m : ℕ) (A : List ℕ) : ℤ :=
  ∑ j ∈ range (m+1), ((A[j]?.getD 0 : ℕ) : ℤ) * ((-3)^j * 3^(2*m+1-2*j))

theorem weight_le (x : ι → Letter) : weight x ≤ Fintype.card ι :=
  (card_filter_le _ _).trans_eq card_univ

theorem self_weight (x : ι → Letter) : inner x x = (weight x : Letter) := by
  have h : ∀ a : Letter, a^2*a = if a ≠ 0 then 1 else 0 := by decide +kernel
  simp only [inner,h,← sum_filter,sum_const,nsmul_eq_mul,mul_one,weight]

theorem even_weight (h : Isotropic C) (x : C) : 2 * (weight x.val / 2) = weight x.val := by
  have he := h x.val x.property x.val x.property
  rw [self_weight] at he
  by_contra hn
  have e : weight x.val = weight x.val/2 + weight x.val/2 + 1 := by omega
  rw [e,Nat.cast_add,Nat.cast_add,twice,zero_add,Nat.cast_one] at he
  exact one_ne_zero he

theorem value_weight (x : ι → Letter) {j : ℕ} (hw : weight x = 2*j) :
    wordValue x = (-3)^j * 3^(Fintype.card ι - 2*j) := by
  have hg : (∏ i ∈ univ.filter (fun i => x i ≠ 0), value (x i)) = δ^weight x := by
    rw [weight,← prod_const]
    exact prod_congr rfl fun i hi => if_neg (mem_filter.mp hi).2
  have hl : (∏ i ∈ univ.filter (fun i => ¬ x i ≠ 0), value (x i)) =
      3^(Fintype.card ι - weight x) := by
    have hcard := card_filter_add_card_filter_not (s:=univ) (fun i => x i ≠ 0)
    rw [card_univ] at hcard
    rw [weight,← hcard,Nat.add_sub_cancel_left,← prod_const]
    exact prod_congr rfl fun i hi => if_pos (not_not.mp (mem_filter.mp hi).2)
  rw [wordValue,← prod_filter_mul_prod_filter_not (p:=fun i => x i ≠ 0),hg,hl,hw,pow_mul,δ_sq]

theorem spectrum_total (h : Isotropic C) (len : Fintype.card ι = 2*m+1)
    {A : List ℕ} (a : HasSpectrum C A) : total C = (signedSum m A : Eis) := by
  let g (x : C) := weight x.val / 2
  have maps : ∀ x ∈ (univ : Finset C), g x ∈ range (m+1) := by
    intro x _
    have hl := weight_le x.val
    rw [len] at hl
    rw [mem_range]
    unfold g
    omega
  rw [total,← sum_fiberwise_of_maps_to maps, signedSum]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  have f : (univ.filter fun x : C => g x = j) =
      univ.filter fun x : C => weight x.val = 2*j := by
    ext x
    simp only [mem_filter,mem_univ,true_and,g]
    have he := even_weight h x
    omega
  rw [f,← a j]
  calc
    _ = ∑ _x ∈ univ.filter (fun x : C => weight x.val = 2*j),
        (-3:Eis)^j * 3^(2*m+1-2*j) := by
      apply sum_congr rfl
      intro x hx
      rw [value_weight x.val (mem_filter.mp hx).2,len]
    _ = _ := by rw [sum_const,nsmul_eq_mul,count]

end
end Theory.HermitianCode
