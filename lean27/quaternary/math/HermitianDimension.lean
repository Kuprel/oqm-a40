import math.FourLetters

/-! # Isotropic subspaces of a quaternary Hermitian space -/

namespace Theory.HermitianCode
noncomputable section

abbrev Code (ι : Type*) := Submodule Letter (ι → Letter)

variable {ι : Type*} [Fintype ι]

def inner (x y : ι → Letter) := ∑ i, (x i)^2 * y i

def Isotropic (C : Code ι) : Prop := ∀ x ∈ C, ∀ y ∈ C, inner x y = 0

theorem inner_add_left (x y z : ι → Letter) :
    inner (x+y) z = inner x z + inner y z := by
  simp only [inner,Pi.add_apply,square_add,add_mul,Finset.sum_add_distrib]

theorem inner_add_right (x y z : ι → Letter) :
    inner x (y+z) = inner x y + inner x z := by
  simp only [inner,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem inner_smul_left (a : Letter) (x y : ι → Letter) :
    inner (a • x) y = a^2 * inner x y := by
  simp only [inner,Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc,Finset.mul_sum]

theorem inner_smul_right (a : Letter) (x y : ι → Letter) :
    inner x (a • y) = a * inner x y := by
  simp only [inner,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem inner_flip (x y : ι → Letter) : inner y x = (inner x y)^2 := by
  have hs (s : Finset ι) : (∑ i ∈ s, x i ^ 2 * y i)^2 =
      ∑ i ∈ s, (x i ^ 2 * y i)^2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,square_add,ih]
  simp only [inner,hs,mul_pow,fourth]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {C : Code ι}

theorem Isotropic.bound (h : Isotropic C) :
    2 * Module.finrank Letter C ≤ Fintype.card ι := by
  classical
  let B : LinearMap.BilinForm Letter (ι → Letter) := dotProductBilin Letter Letter
  have hn : B.Nondegenerate := by
    constructor
    · intro x e
      funext i
      have q : x ⬝ᵥ Pi.single i 1 = 0 := e (Pi.single i 1)
      simpa [dotProduct_single] using q
    · intro x e
      funext i
      have q : Pi.single i 1 ⬝ᵥ x = 0 := e (Pi.single i 1)
      simpa [single_dotProduct] using q
  let f : C → B.orthogonal C := fun x => ⟨fun i => x.val i ^ 2, by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    change y ⬝ᵥ (fun i => x.val i ^ 2) = 0
    rw [dotProduct_comm]
    exact h x.val x.property y hy⟩
  have inj : Function.Injective f := by
    intro x y e
    ext1
    funext i
    have p : x.val i ^ 2 = y.val i ^ 2 := congrFun (congrArg Subtype.val e) i
    rw [← fourth (x.val i),p,fourth]
  have hc := Fintype.card_le_of_injective f inj
  rw [Module.card_eq_pow_finrank (K:=Letter) (V:=C),
    Module.card_eq_pow_finrank (K:=Letter) (V:=B.orthogonal C),
    letters_card, Nat.pow_le_pow_iff_right (by decide : 1 < 4),
    LinearMap.BilinForm.finrank_orthogonal hn,Module.finrank_pi] at hc
  omega

/-- With one coordinate left over, every isotropic word in the dual already lies in the code. -/
theorem Isotropic.maximal (h : Isotropic C)
    (d : Fintype.card ι = 2 * Module.finrank Letter C + 1) {u : ι → Letter}
    (hu : inner u u = 0) (orth : ∀ x ∈ C, inner u x = 0) : u ∈ C := by
  let D := C ⊔ Submodule.span Letter {u}
  have he : Isotropic D := by
    intro x hx y hy
    obtain ⟨a,ha,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b,hb,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have e : inner a u = 0 := by rw [inner_flip,orth _ ha]; simp
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      h a ha b hb,orth b hb,e,hu,mul_zero,add_zero]
  have q := he.bound
  have eq : C = D := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  rw [eq]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

end
end Theory.HermitianCode
