import math.SignedSpectrum

/-!
# An Eisenstein norm condition for odd quaternary codes

In length `2m+1` and dimension `m`, evaluate the enumerator at `i/√3`
and multiply by `3^m`. The answer is a norm, zero, or twice a norm
according to the residue of `m` modulo three.
-/

namespace Theory.HermitianCode
open Finset

def score (m : ℕ) (A : List ℕ) : ℤ :=
  ∑ j ∈ range (m+1), ((A[j]?.getD 0 : ℕ) : ℤ) * ((-1)^j * 3^(m-j))

theorem clear_score (m : ℕ) (A : List ℕ) : signedSum m A = 3^(m+1) * score m A := by
  rw [signedSum,score,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [show (-3 : ℤ) = -1 * 3 by norm_num,mul_pow]
  have he : (3:ℤ)^j * 3^(2*m+1-2*j) = 3^(m+1) * 3^(m-j) := by
    rw [← pow_add,← pow_add]
    congr 1
    rw [mem_range] at hj
    omega
  rw [mul_assoc ((-1:ℤ)^j),he]
  ring

theorem Represented.strip_three {n : ℤ} (h : Represented (3*n)) : Represented n := by
  obtain ⟨x,y,e⟩ := h
  have hs : (3 : ℤ) ∣ (x+y)^2 := ⟨n+x*y,by unfold form at e; linear_combination e⟩
  obtain ⟨k,hk⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow hs
  have hx : x = 3*k-y := by linarith
  subst x
  exact ⟨y-k,y-2*k,by unfold form at *; linarith⟩

theorem Represented.remove_three {n : ℤ} {k : ℕ}
    (h : Represented (3^k * n)) : Represented n := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (Represented.strip_three (by rwa [pow_succ',mul_assoc] at h))

theorem Represented.half {n : ℤ} (h : Represented (2*n)) :
    ∃ x y, n = 2 * form x y := by
  obtain ⟨x,y,e⟩ := h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := inert_dvd two_irreducible (x:=x) (y:=y) ⟨n,by simpa using e⟩
  refine ⟨a,b,?_⟩
  norm_num at ha hb
  rw [ha,hb] at e
  unfold form at *
  linarith

variable {ι : Type*} [Fintype ι] {m : ℕ} {C : Code ι} {A : List ℕ}

theorem norm_equation (e : Pairing m ι) (h : Isotropic C)
    (d : Module.finrank Letter C = m) (a : HasSpectrum C A) :
    (4:ℤ)^shared e C * (3^(3*m+2) * score m A) =
      (moment e C value).norm + 2 * (moment e C cross).norm := by
  have q := pairing_norm e C h d
  rw [spectrum_total h (length_eq e) a,clear_score,norm_eq,norm_eq] at q
  apply Int.cast_injective (α:=Eis)
  push_cast at q ⊢
  rw [show 3*m+2 = (2*m+1)+(m+1) by omega,pow_add,mul_assoc ((3:Eis)^(2*m+1))]
  exact q

theorem spectrum_law (h : Isotropic C) (len : Fintype.card ι = 2*m+1)
    (d : Module.finrank Letter C = m) (a : HasSpectrum C A) :
    (m%3 = 0 → Represented (score m A)) ∧
    (m%3 = 1 → score m A = 0) ∧
    (m%3 = 2 → ∃ x y, score m A = 2 * form x y) := by
  let e : Pairing m ι := Fintype.equivOfCardEq (by
    rw [len,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
    omega)
  have q := norm_equation e h d a
  refine ⟨fun h₀ => ?_,fun h₁ => ?_,fun h₂ => ?_⟩
  · rw [cross_moment_zero e C (by omega),QuadraticAlgebra.norm_zero,mul_zero,add_zero] at q
    exact (Represented.remove_four (k:=shared e C) (n:=3^(3*m+2) * score m A)
      (q.symm ▸ represented_norm _)).remove_three
  · rw [cross_moment_zero e C (by omega),value_moment_zero e C (by omega),
      QuadraticAlgebra.norm_zero,mul_zero,add_zero] at q
    simpa using q
  · rw [value_moment_zero e C (by omega),QuadraticAlgebra.norm_zero,zero_add] at q
    have hr : Represented (4^shared e C * (3^(3*m+2) * (2*score m A))) := by
      rw [show (4:ℤ)^shared e C * (3^(3*m+2) * (2*score m A)) =
        2 * (4^shared e C * (3^(3*m+2) * score m A)) by ring,q,← mul_assoc]
      exact (represented_norm _).four
    exact hr.remove_four.remove_three.half

end Theory.HermitianCode
