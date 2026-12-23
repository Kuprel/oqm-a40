import math.HermitianDimension
import math.PairKernel
import math.EisensteinArithmetic

/-!
# Character cancellation in a maximal isotropic code

The two sums over codewords cancel for any isotropic shift outside
the code. A shift in the code contributes a copy of the same signed
weight sum for each choice of the first word.
-/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical

variable {ι : Type*} [Fintype ι] {C : Code ι}

def wordValue (x : ι → Letter) : Eis := ∏ i, value (x i)
def kernel (x u y : ι → Letter) : Eis := ∏ i, entry (x i) (u i) (y i)

def total (C : Code ι) := ∑ x : C, wordValue x.val
def contraction (C : Code ι) (u : ι → Letter) :=
  ∑ x : C, ∑ y : C, kernel x.val u y.val

theorem sign_sum (f : ι → Letter) : sign (∑ i, f i) = ∏ i, sign (f i) := by
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [sign_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,sign_add,ih]

theorem Isotropic.entry_formula (h : Isotropic C) (u : ι → Letter) (x y : C) :
    kernel x.val u y.val =
      sign (inner x.val u + inner u y.val) * wordValue (x.val + u + y.val) := by
  simp only [kernel,entry,Finset.prod_mul_distrib,← sign_sum,Finset.sum_add_distrib]
  change sign (inner x.val u + inner (x.val+u) y.val + inner y.val y.val) * _ = _
  rw [inner_add_left,h _ x.property _ y.property,h _ y.property _ y.property,zero_add,add_zero]
  rfl

theorem Isotropic.inside (h : Isotropic C) {u : ι → Letter} (hu : u ∈ C) :
    contraction C u = (Fintype.card C : Eis) * total C := by
  have he (x : C) : (∑ y : C, kernel x.val u y.val) = total C := by
    refine Fintype.sum_equiv (Equiv.addLeft (x + (⟨u,hu⟩ : C))) _ _ (fun y => ?_)
    rw [h.entry_formula,h _ x.property _ hu,h _ hu _ y.property,add_zero,sign_zero,one_mul]
    rfl
  simp [contraction,he]

theorem Isotropic.find_shift (h : Isotropic C)
    (d : Fintype.card ι = 2 * Module.finrank Letter C + 1)
    {u : ι → Letter} (hu : inner u u = 0) (out : u ∉ C) :
    ∃ c : C, inner u c.val = rot := by
  have hn : ¬ ∀ x ∈ C, inner u x = 0 := fun h' => out (h.maximal d hu h')
  push Not at hn
  obtain ⟨x,hx,hne⟩ := hn
  exact ⟨⟨(rot/inner u x) • x,C.smul_mem _ hx⟩,by
    rw [inner_smul_right,div_mul_cancel₀ _ hne]⟩

theorem Isotropic.outside (h : Isotropic C)
    (d : Fintype.card ι = 2 * Module.finrank Letter C + 1)
    {u : ι → Letter} (hu : inner u u = 0) (out : u ∉ C) : contraction C u = 0 := by
  obtain ⟨c,hc⟩ := h.find_shift d hu out
  have hc' : inner c.val u = rot^2 := by rw [inner_flip,hc]
  have shift (x y : C) :
      kernel x.val u y.val = -kernel (x+c).val u (y+c).val := by
    have co : c.val + c.val = 0 := funext fun i => twice _
    have q : x.val + c.val + u + (y.val+c.val) = x.val + u + y.val := by
      calc
        _ = x.val+u+y.val+(c.val+c.val) := by ac_rfl
        _ = _ := by rw [co,add_zero]
    rw [h.entry_formula,h.entry_formula]
    simp only [Submodule.coe_add,inner_add_left,inner_add_right,hc,hc',q]
    rw [show inner x.val u + rot^2 + (inner u y.val + rot) =
      (rot+rot^2)+(inner x.val u+inner u y.val) by ac_rfl,
        sign_add (rot+rot^2),sign_rot]
    simp
  apply twice_zero
  simp only [contraction,← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.addRight c) _ _ ?_
  intro x
  exact Fintype.sum_equiv (Equiv.addRight c) _ _ (shift x)

theorem Isotropic.contraction_formula (h : Isotropic C)
    (d : Fintype.card ι = 2 * Module.finrank Letter C + 1)
    {u : ι → Letter} (hu : inner u u = 0) :
    contraction C u = if u ∈ C then (Fintype.card C : Eis) * total C else 0 := by
  split
  · exact h.inside ‹_›
  · exact h.outside d hu ‹_›

end
end Theory.HermitianCode
