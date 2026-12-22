import A40.Components
import A40.Edge

/-!
# Squaring the transverse component

Complex conjugation of the output can be implemented here without an
antiunitary gate. Reverse the Pauli multiplication order at both ends
of the action table. The input reversal exchanges X and Z, preserving
all input weights. The output reversal negates Y.
-/
open A40.ManyBitPauli UnsolvedTargets
open scoped Fin.CommRing
namespace A40.TwoAxis
noncomputable section
variable {m n : ℕ}

def yBit (a : Fin 4) := decide (a = 2)

theorem flip_rule : ∀ a b : Fin 4, (flip a = 0 ↔ a = 0) ∧
    flip (plusDigit a b) = plusDigit (flip a) (flip b) ∧
    exponent (flip a) (flip b) = -exponent a b ∧
    exponent a b + signBit (yBit (plusDigit a b)) =
      signBit (yBit a) + signBit (yBit b) + -exponent a b := by decide +kernel

def rev (s : Labels n) : Labels n := fun i => flip (s i)
def negY (s : Labels n) := Blocks.parity (fun i => yBit (s i))

theorem rev_join (s r : Labels n) : rev (join s r) = join (rev s) (rev r) :=
  funext fun i => (flip_rule (s i) (r i)).2.1

theorem rev_weight (s : Labels n) : weight (rev s) = weight s := by
  simp only [weight,rev,ne_eq,(flip_rule _ 0).1]

theorem rev_twist (s r : Labels n) : twist (rev s) (rev r) = -twist s r := by
  simp only [twist,rev,(flip_rule _ _).2.2.1,Finset.sum_neg_distrib]

theorem negY_rule (s r : Labels n) :
    twist s r + signBit (negY (join s r)) =
      signBit (negY s) + signBit (negY r) + -twist s r := by
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (flip_rule (s i) (r i)).2.2.2)
  simpa only [twist,negY,Blocks.parity_bit,join,Finset.sum_add_distrib,
    Finset.sum_neg_distrib] using h

theorem negY_label (a : Fin 4) (x : Bits m) : negY (label a x) = yBit a := by
  have eq : signBit (negY (label a x)) = signBit (yBit a) := by
    rw [negY,Blocks.parity_bit,Fin.sum_univ_succ,label_zero]
    have h (i : Fin m) : signBit (yBit (label a x i.succ)) = 0 := by
      rw [label_succ]; split <;> rfl
    simp only [h,Finset.sum_const_zero,add_zero]
  have hinj : ∀ a b, signBit a = signBit b → a = b := by decide
  exact hinj _ _ eq

def mirror (D : Action n) : Action n :=
  ⟨fun s => rev (D.image s),fun s => D.minus s ^^ negY s⟩

theorem mirror_law {D : Action n} (hd : D.law) : (mirror D).law := by
  have neg (b) : -signBit b = signBit b := by cases b <;> rfl
  have hz : negY (0 : Labels n) = false := by
    have h : signBit (negY (0 : Labels n)) = 0 := by
      rw [negY,Blocks.parity_bit]
      simp [yBit,signBit]
    cases he : negY (0 : Labels n)
    · rfl
    · rw [he] at h; exact False.elim (by revert h; decide)
  refine ⟨?_,by simp [mirror,hd.2.1,hz],fun s r => ⟨?_,?_⟩⟩
  · simp only [mirror,hd.1]; rfl
  · simp only [mirror,(hd.2.2 s r).1,rev_join]
  · have h := congrArg Neg.neg (hd.2.2 s r).2
    simp only [neg_add,neg] at h
    simp only [mirror,rev_twist,Blocks.bit_xor]
    linear_combination h + negY_rule s r

theorem mirror_coset (D : Action (m+1)) (a : Fin 4) :
    coset (mirror D) a = coset D a * Blocks.sign (yBit a) := by
  rw [coset,coset,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  change Real.sqrt 7 ^ (_-weight (rev _)) * Blocks.sign (D.minus _ ^^ negY (label a x)) =
    (Real.sqrt 7 ^ (_-weight _) * Blocks.sign (D.minus _)) * Blocks.sign _
  rw [rev_weight,Blocks.sign_xor,negY_label,mul_assoc]

theorem transverse : magicStateThreshold ↔
    ∃ m, ∃ D : Action (m+1), D.law ∧
      (coset D 0 - coset D 3)^2 < coset D 1^2 + coset D 2^2 := by
  constructor
  · intro h
    obtain ⟨m,D,hd,hg⟩ := criterion.mp h
    have h₀ := (coset_gt_z hd).le
    refine ⟨m,D,hd,?_⟩
    have he := (sq_lt_sq₀ (sub_nonneg.mpr h₀) (by linarith : 0 ≤ coset D 1)).mpr (by linarith)
    linarith [sq_nonneg (coset D 2)]
  · rintro ⟨m,D,hd,hg⟩
    apply criterion.mpr
    refine ⟨_,even D (mirror D),even_law hd (mirror_law hd),?_⟩
    simp [even_coset,mirror_coset,Blocks.sign,yBit]
    nlinarith

#print axioms transverse
end
end A40.TwoAxis
