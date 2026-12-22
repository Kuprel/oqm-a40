import A40.FiveMap
import A40.Positive

/-!
# Independent choices of Pauli axis

A uniform upper bound on an individual Clifford branch also bounds
a sum over different axis choices. This implements averaging without
enlarging the target to allow randomness or adaptive protocols.
-/
open A40.ManyBitPauli
open scoped Fin.CommRing

namespace A40
variable {m k : ℕ}

def cycleAxis : Fin 3 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![0,2,3,1], ![0,3,1,2]]

theorem cycle_rules : ∀ (u : Fin 3) (a b : Fin 4),
    cycleAxis u 0 = 0 ∧ cycleAxis u (plusDigit a b) = plusDigit (cycleAxis u a) (cycleAxis u b) ∧
    exponent (cycleAxis u a) (cycleAxis u b) = exponent a b := by decide +kernel

def cycleFirst (m : ℕ) (u : Fin 3) : Action (m+1) where
  image s := Fin.cons (cycleAxis u (s 0)) (fun i => s i.succ)
  minus _ := false

theorem cycle_law (m : ℕ) (u : Fin 3) : (cycleFirst m u).law := by
  refine ⟨?_,rfl,fun s r => ⟨?_,?_⟩⟩
  · funext j
    cases j using Fin.cases with
    | zero => exact (cycle_rules u 0 0).1
    | succ j => simp [cycleFirst]
  · funext j
    cases j using Fin.cases with
    | zero => exact (cycle_rules u (s 0) (r 0)).2.1
    | succ j => simp [cycleFirst,join]
  · simp only [twist,Fin.sum_univ_succ,cycleFirst,signBit,Bool.false_eq_true,if_false,
      Fin.cons_zero,Fin.cons_succ,add_zero,zero_add,(cycle_rules u _ _).2.2]

noncomputable section
def coord (D : Action (m+1)) : ℝ :=
  (coset D 1 + coset D 2 + coset D 3)/(3*coset D 0)

theorem coord_eq {D : Action (m+1)} (hd : D.law) :
    3*coset D 0 * coord D = coset D 1 + coset D 2 + coset D 3 :=
  mul_div_cancel₀ _ (mul_pos (by norm_num) (coset_pos hd)).ne'

theorem coord_wins {D : Action (m+1)} (hd : D.law) : beats D ↔ t < coord D := by
  have hp := coset_pos hd
  rw [beats,and_iff_right hp, t, coord, div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul,mul_comm _ (Real.sqrt 7)]

theorem permute_coset (D : Action (m+1)) (u : Fin 3) (a : Fin 4) :
    coset (thenDo (cycleFirst m u) D) a = coset D (cycleAxis u a) := by
  unfold coset
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Blocks.sequential]
  have he : (cycleFirst m u).image (label a x) = label (cycleAxis u a) x := by
    simp only [cycleFirst,label_zero,label_succ]
    rfl
  simp [he,Blocks.sign,show (cycleFirst m u).minus (label a x) = false from rfl]

theorem twirled {D : Action (m+1)} (hd : D.law) (a : Fin 4) :
    ∑ u, coset (thenDo (cycleFirst m u) D) a = 3*coset D 0 * axial (coord D) a := by
  simp only [permute_coset,Fin.sum_univ_three,axial]
  fin_cases a <;> simp [cycleAxis,coord_eq hd] <;> ring

theorem distribute (R : Action (k+1)) (g : Fin 3 → Fin 4 → ℝ) (a : Fin 4) :
    ∑ w : Fin (k+1) → Fin 3, transform R (fun i => g (w i)) a =
      transform R (fun _ b => ∑ j, g j b) a := by
  unfold transform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, Fintype.prod_sum (κ:=fun _ : Fin (k+1) => Fin 3)
      (fun i j => g j (R.image (label a x) i))]

theorem homogeneous (R : Action (k+1)) (f : Fin 4 → ℝ) (a : Fin 4) (c : ℝ) :
    transform R (fun _ b => c * f b) a = c^(k+1) * transform R (fun _ => f) a := by
  simp only [transform,Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ,Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

def roundFive (D : Action (m+1)) (w : Fin 5 → Fin 3) :=
  Blocks.combine (Blocks.layout 4 m) (circuit Five.axes) (fun i => thenDo (cycleFirst m (w i)) D)

theorem round_law {D : Action (m+1)} (hd : D.law) (w : Fin 5 → Fin 3) :
    (roundFive D w).law :=
  Blocks.combine_law _ (circuit_law _) (fun _ => then_law (cycle_law _ _) hd)

theorem round_sums {D : Action (m+1)} (hd : D.law) (a : Fin 4) :
    (∑ w, coset (roundFive D w) a) =
      (3*coset D 0)^5 * (if a = 0 then Five.denom (coord D) else Five.numer (coord D)) := by
  simp only [roundFive,Blocks.moments]
  rw [distribute (k:=4) (circuit Five.axes) (fun u => coset (thenDo (cycleFirst m u) D))]
  simp only [twirled hd, homogeneous, Five.polynomials]

theorem round_bound {D : Action (m+1)} (hd : D.law) {c : ℝ}
    (h : ∀ w, coord (roundFive D w) ≤ c) : Five.numer (coord D) ≤ c * Five.denom (coord D) := by
  have hb (w) : coset (roundFive D w) 1 + coset (roundFive D w) 2 + coset (roundFive D w) 3 ≤
      3*c * coset (roundFive D w) 0 := by
    have hw := round_law hd w
    have hp := coset_pos hw
    have hs := mul_le_mul_of_nonneg_left (h w) (by positivity : 0 ≤ 3*coset (roundFive D w) 0)
    rw [coord_eq hw] at hs
    linarith
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => hb w)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,round_sums hd] at hs
  simp at hs
  have hp := coset_pos hd
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*(3*coset D 0)^5)
  linarith

#print axioms round_bound
end
end A40
