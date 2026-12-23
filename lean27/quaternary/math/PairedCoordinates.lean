import math.CodeContraction

/-!
# Pairing all but one letter

One calculation sums over the two codewords first. The other sums over
the common shift on each pair, independently of every other pair.
-/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical

variable {ι : Type*} {m : ℕ}
abbrev Pairing (m : ℕ) (ι : Type*) := Option (Fin m ⊕ Fin m) ≃ ι
variable (e : Pairing m ι)

def paired (e : Pairing m ι) : (Fin m → Letter) →ₗ[Letter] (ι → Letter) where
  toFun t i := (e.symm i).elim 0 (Sum.elim t t)
  map_add' x y := by
    ext1 i
    obtain ⟨i,rfl⟩ := e.surjective i
    rcases i with _|(_|_) <;> simp
  map_smul' a x := by
    ext1 i
    obtain ⟨i,rfl⟩ := e.surjective i
    rcases i with _|(_|_) <;> simp

theorem paired_none (t) : paired e t (e none) = 0 := by simp [paired]

theorem paired_left (t i) : paired e t (e (some (.inl i))) = t i := by simp [paired]

theorem paired_right (t i) : paired e t (e (some (.inr i))) = t i := by simp [paired]

variable [Fintype ι]

theorem paired_self (t) : inner (paired e t) (paired e t) = 0 := by
  rw [inner,← Equiv.sum_comp e,Fintype.sum_option,Fintype.sum_sum_type]
  simp only [paired_none,paired_left,paired_right,mul_zero,zero_add,twice]

variable {C : Code ι}

include e in
theorem length_eq : Fintype.card ι = 2*m+1 := by
  rw [← Fintype.card_congr e]
  simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
  omega

def shared (C : Code ι) := Module.finrank Letter (C.comap (paired e))

theorem sum_paired (h : Isotropic C) (d : Module.finrank Letter C = m) :
    (∑ t, contraction C (paired e t)) =
      4^shared e C * (4^m * total C) := by
  have hn : Fintype.card ι = 2 * Module.finrank Letter C + 1 := by
    rw [d]
    exact length_eq e
  simp only [fun t => h.contraction_formula hn (paired_self e t)]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun t => paired e t ∈ C)).card = 4^shared e C := by
    change (Finset.univ.filter (fun t => t ∈ C.comap (paired e))).card = _
    rw [← Fintype.card_subtype,Module.card_eq_pow_finrank (K:=Letter) (V:=C.comap (paired e)),
      letters_card]
    rfl
  rw [hc,Module.card_eq_pow_finrank (K:=Letter) (V:=C),letters_card,d]
  push_cast
  rfl

def wedges (x : ι → Letter) : Eis :=
  ∏ i : Fin m, bracket (x (e (some (.inl i)))) (x (e (some (.inr i))))

def amplitude (f : Letter → Eis) (x : ι → Letter) : Eis :=
  f (x (e none)) * wedges e x

def localPair (x y : ι → Letter) (i : Fin m) (a : Letter) :=
  entry (x (e (some (.inl i)))) a (y (e (some (.inl i)))) *
    entry (x (e (some (.inr i)))) a (y (e (some (.inr i))))

theorem pair_expansion (x y : ι → Letter) :
    (∑ t, kernel x (paired e t) y) =
      entry (x (e none)) 0 (y (e none)) * ∏ i, ∑ a, localPair e x y i a := by
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [kernel,← Equiv.prod_comp e,Fintype.prod_option,Fintype.prod_sum_type]
  simp only [paired_none,paired_left,paired_right,localPair,Finset.prod_mul_distrib]

omit [Fintype ι] in
theorem sum_local (x y : ι → Letter) :
    9^m * (∏ i, ∑ a, localPair e x y i a) = 4^m * (wedges e x * star (wedges e y)) := by
  have h := Finset.prod_congr (s₁:=Finset.univ) rfl (fun i _ => pair_identity
    (x (e (some (.inl i)))) (y (e (some (.inl i))))
    (x (e (some (.inr i)))) (y (e (some (.inr i)))))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  simpa only [wedges,star_prod,localPair] using h

theorem word_pair_identity (x y : ι → Letter) :
    3^(2*m+1) * (∑ t, kernel x (paired e t) y) =
      4^m * (amplitude e value x * star (amplitude e value y) +
          2 * (amplitude e cross x * star (amplitude e cross y))) := by
  rw [pair_expansion,pow_succ,pow_mul,show (3:Eis)^2 = 9 by norm_num]
  have h := singleton_identity (x (e none)) (y (e none))
  simp only [amplitude,star_mul]
  rw [show (9:Eis)^m * 3 * (entry (x (e none)) 0 (y (e none)) *
       (∏ i, ∑ a, localPair e x y i a)) =
       (3*entry (x (e none)) 0 (y (e none))) *
       (9^m * ∏ i, ∑ a, localPair e x y i a) by ring, h,sum_local]
  ring

end
end Theory.HermitianCode
