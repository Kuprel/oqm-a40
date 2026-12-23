import math.CodeProjector
import math.BinaryKrawtchouk
import math.SpectrumNorm

/-! # Recovering the diagonal sums from a weight distribution -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

def sphereSum (m r : ℕ) (A : List ℕ) : ℤ :=
  ∑ j ∈ range (m+1), ((A[j]?.getD 0 : ℕ) : ℤ) *
    ((-3)^j * 3^(2*m+1-2*j) * kraw (2*m+1) (2*j) r)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {C : Code ι} {A : List ℕ}

theorem initial_value (C : Code ι) : project C ∅ ∅ = total C := by
  simp [project,tensor_empty,phase,total]
  congr 2
  exact Subsingleton.elim _ _

theorem initial_spectrum (h : Isotropic C) (len : Fintype.card ι = 2*m+1)
    (a : HasSpectrum C A) : diagonal C ∅ = signedSum m A := by
  simp [diagonal,initial_value,spectrum_total h len a]

theorem sum_diagonal (x : ι → Letter) (r : ℕ) :
    ∑ T ∈ univ.powersetCard r, tensor x T T =
      wordValue x * (kraw (Fintype.card ι) (weight x) r : Eis) := by
  rw [show weight x = (supp x).card from rfl,← character_sum]
  push_cast
  simp only [tensor_diag,mul_sum]

theorem code_diagonal (h : Isotropic C) (len : Fintype.card ι = 2*m+1)
    (a : HasSpectrum C A) (r : ℕ) :
    ∑ T ∈ univ.powersetCard r, project C T T = (sphereSum m r A : Eis) := by
  let g (x : C) := weight x.val / 2
  have maps : ∀ x ∈ (univ : Finset C), g x ∈ range (m+1) := by
    intro x _
    have hl := weight_le x.val
    rw [len] at hl
    rw [mem_range]; unfold g; omega
  unfold project
  rw [sum_comm,← sum_fiberwise_of_maps_to maps,sphereSum]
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
        (-3:Eis)^j * 3^(2*m+1-2*j) * (kraw (2*m+1) (2*j) r : Eis) := by
      apply sum_congr rfl
      intro x hx
      have ex := (mem_filter.mp hx).2
      rw [sum_diagonal,value_weight x.val ex,ex,len]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,count]
      congr 5
      exact Subsingleton.elim _ _

theorem sphere_diagonal (h : Isotropic C) (len : Fintype.card ι = 2*m+1)
    (a : HasSpectrum C A) (r : ℕ) :
    ∑ T ∈ univ.powersetCard r, diagonal C T = sphereSum m r A := by
  let re : Eis →+ ℤ := ⟨⟨fun z => z.re,rfl⟩,fun _ _ => rfl⟩
  change (∑ T ∈ univ.powersetCard r, re (project C T T)) = _
  rw [← map_sum,code_diagonal h len a]
  simp [re]

theorem column_energy (h : Isotropic C) (r : ℕ) :
    (2:ℤ)^r * ∑ T ∈ univ.powersetCard r, (project C T ∅).norm ≤
      diagonal C ∅ * ∑ T ∈ univ.powersetCard r, diagonal C T := by
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun T hT => by simpa only [(mem_powersetCard.mp hT).2] using h.entry_bound T)

end
end Theory.HermitianCode
