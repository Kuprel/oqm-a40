import math.QuaternaryTable
import math.CodeContraction

/-! # Tensor identities indexed by subsets of the coordinates -/

namespace Theory.HermitianCode
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def bit (S : Finset ι) (i : ι) : Bool := decide (i ∈ S)
def phase (x : ι → Letter) (S : Finset ι) := ∏ i ∈ S, color (x i)

variable [Fintype ι]

def supp (x : ι → Letter) := univ.filter (fun i => x i ≠ 0)

omit [DecidableEq ι] in
@[simp] theorem in_supp {x : ι → Letter} {i : ι} : i ∈ supp x ↔ x i ≠ 0 := by
  simp [supp]

omit [DecidableEq ι] in
theorem phase_zero {x : ι → Letter} {S : Finset ι} (h : ¬S ⊆ supp x) :
    phase x S = 0 := by
  obtain ⟨i,hi,hx⟩ := not_subset.mp h
  rw [in_supp,not_not] at hx
  exact prod_eq_zero hi (by rw [hx,color_zero])

omit [DecidableEq ι] in
theorem phase_unit {x : ι → Letter} {S : Finset ι} (h : S ⊆ supp x) :
    phase x S * star (phase x S) = 1 := by
  rw [phase,star_prod,← prod_mul_distrib]
  exact prod_eq_one fun i hi => color_conj _ (in_supp.mp (h hi))

def bitEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset ι ≃ (ι → Bool) where
  toFun := bit
  invFun f := univ.filter (fun i => f i = true)
  left_inv S := by ext i; simp [bit]
  right_inv f := by funext i; simp [bit]

theorem bit_prod (S : Finset ι) (f : ι → Eis) :
    (∏ i, if bit S i = true then f i else 1) = ∏ i ∈ S, f i := by
  rw [← prod_filter]
  congr 1
  ext i; simp [bit]

theorem bit_pow (S : Finset ι) (z : Eis) :
    (∏ i, if bit S i = true then z else 1) = z^S.card := by
  rw [bit_prod,prod_const]

def tensor (x : ι → Letter) (S T : Finset ι) : Eis :=
  ∏ i, cell (x i) (bit S i) (bit T i)

theorem tensor_mul (x y : ι → Letter) (S T : Finset ι) :
    (∑ R, tensor x S R * tensor y R T) =
      3^Fintype.card ι * sign (inner x y) * tensor (x+y) S T := by
  let f (i : ι) (b : Bool) := cell (x i) (bit S i) b * cell (y i) b (bit T i)
  calc
    _ = ∑ t : ι → Bool, ∏ i, f i (t i) :=
      Fintype.sum_equiv (bitEquiv ι) _ _ fun R => by rw [tensor,tensor,← prod_mul_distrib]; rfl
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp only [f,cell_mul,prod_mul_distrib,prod_const,card_univ,← sign_sum,inner,tensor,
        Pi.add_apply]

theorem tensor_star (x : ι → Letter) (h : inner x x = 0) (S T : Finset ι) :
    2^S.card * tensor x S T = 2^T.card * star (tensor x T S) := by
  have q := prod_congr (s₁:=univ) rfl fun i _ => cell_star (x i) (bit S i) (bit T i)
  simp only [prod_mul_distrib,bit_pow,← sign_sum] at q
  have hs : sign (∑ i, (x i)^2*x i) = 1 := (congrArg sign h).trans sign_zero
  simpa only [hs,one_mul,tensor,star_prod] using q

theorem tensor_empty (x : ι → Letter) (T : Finset ι) :
    tensor x ∅ T = wordValue x * (2^T.card * phase x T) := by
  have b (i : ι) : bit ∅ i = false := by simp [bit]
  simp only [tensor,b,cell_first,prod_mul_distrib,bit_pow,bit_prod,phase,wordValue]

theorem tensor_supp (x : ι → Letter) (T : Finset ι) :
    phase x (supp x) * tensor x (supp x) T = wordValue x * ((-1)^T.card * phase x T) := by
  have q := prod_congr (s₁:=univ) rfl fun i _ => cell_last (x i) (bit T i)
  simp only [prod_mul_distrib,bit_pow,bit_prod] at q
  rw [phase,supp,prod_filter,tensor]
  simpa only [phase,wordValue,bit,supp,mem_filter,mem_univ,true_and] using q

theorem tensor_diag (x : ι → Letter) (S : Finset ι) :
    tensor x S S = wordValue x * (-1)^(S ∩ supp x).card := by
  have he : (univ.filter fun i => bit S i = true ∧ x i ≠ 0) = S ∩ supp x := by
    ext i; simp [bit]
  simp only [tensor,cell_diag,prod_mul_distrib,← prod_filter,prod_const,he,wordValue]

theorem tensor_rot (x : ι → Letter) (S : Finset ι) :
    tensor (rot • x) S ∅ = (ζ^2)^S.card * tensor x S ∅ := by
  have b (i : ι) : bit ∅ i = false := by simp [bit]
  simp only [tensor,Pi.smul_apply,smul_eq_mul,b,cell_rotate,prod_mul_distrib,bit_pow]

end
end Theory.HermitianCode
