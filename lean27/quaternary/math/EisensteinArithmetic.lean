import math.FourLetters

/-! # Small arithmetic facts for the Eisenstein norm -/

namespace Theory.HermitianCode

def form (x y : ℤ) : ℤ := x*x - x*y + y*y

theorem norm_formula (z : Eis) : z.norm = form z.re z.im := by
  rw [QuadraticAlgebra.norm_def,form]
  ring

theorem norm_zero_iff {z : Eis} : z.norm = 0 ↔ z = 0 := by
  constructor
  · rw [norm_formula,form]
    intro h
    have hz : z.re = 0 := by nlinarith [sq_nonneg (z.re - z.im),sq_nonneg z.im]
    have hi : z.im = 0 := by rw [hz] at h; nlinarith
    exact QuadraticAlgebra.ext hz hi
  · rintro rfl; exact QuadraticAlgebra.norm_zero

scoped instance eisNoZeroDivisors : NoZeroDivisors Eis where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have e := norm_zero_iff.mpr h
    rw [map_mul, mul_eq_zero, norm_zero_iff, norm_zero_iff] at e
    exact e

theorem twice_zero {z : Eis} (h : z = -z) : z = 0 := by
  have e : 2*z = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h
  exact (mul_eq_zero.mp e).resolve_left (by decide +kernel)

theorem norm_eq (z : Eis) : z * star z = (z.norm : Eis) := by
  simpa using (QuadraticAlgebra.algebraMap_norm_eq_mul_star z).symm

/-- A necessary condition for the signed value of the enumerator. -/
def Represented (n : ℤ) : Prop := ∃ x y : ℤ, form x y = n

theorem represented_norm (z : Eis) : Represented z.norm :=
  ⟨_,_,(norm_formula z).symm⟩

theorem Represented.four {n : ℤ} (h : Represented n) : Represented (4*n) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨2*x,2*y,by unfold form; ring⟩

theorem inert_dvd {p : ℕ} [Fact p.Prime]
    (irr : ∀ z : ZMod p, z*z - z + 1 ≠ 0)
    {x y : ℤ} (h : (p : ℤ) ∣ form x y) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [form,Int.cast_add,Int.cast_mul,Int.cast_sub] at h
  by_cases hy : (y : ZMod p) = 0
  · simp [hy] at h
    exact ⟨h,hy⟩
  · exfalso
    apply irr ((x : ZMod p)/y)
    field_simp
    linear_combination h

theorem Represented.strip {p : ℕ} [Fact p.Prime]
    (irr : ∀ z : ZMod p, z*z - z + 1 ≠ 0)
    {n : ℤ} (h : Represented ((p : ℤ)^2*n)) : Represented n := by
  obtain ⟨x,y,e⟩ := h
  have hk : (p:ℤ) ∣ form x y := ⟨(p:ℤ)*n,by rw [e]; ring⟩
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert_dvd irr hk
  refine ⟨a,b,?_⟩
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  rw [← e]; unfold form; ring

theorem two_irreducible : ∀ z : ZMod 2, z*z - z + 1 ≠ 0 := by decide +kernel

theorem Represented.remove_four {n : ℤ} {k : ℕ}
    (h : Represented (4^k * n)) : Represented n := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply Represented.strip two_irreducible
    simpa [pow_succ',mul_assoc] using h

end Theory.HermitianCode
