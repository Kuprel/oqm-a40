import math.SpectrumNorm

/-! # Arithmetic exclusions for Hermitian weight distributions -/

namespace Theory.HermitianCode

/-- The two possible scalings, including the zero case. -/
def candidateNorm (m : ℕ) (A : List ℕ) : ℤ :=
  if m%3 = 0 then score m A else 2 * score m A

variable {ι : Type*} [Fintype ι] {m : ℕ} {C : Code ι} {A : List ℕ}

theorem necessary_norm (h : Isotropic C) (len : Fintype.card ι = 2*m+1)
    (d : Module.finrank Letter C = m) (a : HasSpectrum C A) :
    Represented (candidateNorm m A) := by
  obtain ⟨z,o,t⟩ := spectrum_law h len d a
  rw [candidateNorm]
  split
  · exact z ‹_›
  · rcases show m%3 = 1 ∨ m%3 = 2 by omega with he|he
    · rw [o he,mul_zero]
      exact ⟨0,0,rfl⟩
    · obtain ⟨x,y,hxy⟩ := t he
      rw [hxy,← mul_assoc]
      exact Represented.four ⟨x,y,rfl⟩

theorem inert_obstruction {p : ℕ} [Fact p.Prime] {n : ℤ}
    (irr : ∀ z : ZMod p, z*z - z + 1 ≠ 0)
    (dv : (p : ℤ) ∣ n) (nd : ¬ (p : ℤ)^2 ∣ n) : ¬Represented n := by
  rintro ⟨x,y,rfl⟩
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert_dvd irr dv
  exact nd ⟨form a b,by unfold form; ring⟩

theorem dyadic_obstruction {k : ℕ} {n : ℤ}
    (dv : 2 ∣ n) (nd : ¬ 4 ∣ n) : ¬Represented (4^k * n) := by
  intro h
  exact inert_obstruction two_irreducible (by simpa using dv)
    (by norm_num; exact nd) h.remove_four

end Theory.HermitianCode
