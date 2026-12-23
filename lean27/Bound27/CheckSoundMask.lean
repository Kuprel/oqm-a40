import Bound27.Check
import Bound27.CheckSoundKraw

/-!
# The sign test of the packed residual

If every slot of `R = ∑_{c < G} r c X^c`, `X = 2^B`, is below `2^(B-1)` in
absolute value, then `R + bias` has the digits `r c + 2^(B-1)`, and the mask
test sees the top bit of each kept slot, which is set exactly when `r c ≥ 0`.
-/

namespace Bound27.Check
open Finset

theorem force_eq {β : Sort _} (a : ℕ) (k : ℕ → β) : force a k = k a := by
  unfold force; split <;> rfl

theorem colMaskAcc_testBit (B : ℕ) : ∀ (cs : List ℕ) (acc i : ℕ),
    (acc.testBit i = true ∨ ∃ c ∈ cs, i = B * c + (B - 1)) → (colMaskAcc B cs acc).testBit i = true
  | [], acc, i, h => by
      rcases h with h | ⟨c, hc, _⟩
      · exact h
      · simp at hc
  | c :: cs, acc, i, h => by
      rw [colMaskAcc, force_eq]
      apply colMaskAcc_testBit B cs
      rcases h with h | ⟨c', hc', rfl⟩
      · left; rw [Nat.testBit_or, h, Bool.true_or]
      · rcases List.mem_cons.1 hc' with rfl | hc'
        · left; rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
        · right; exact ⟨c', hc', rfl⟩

theorem colMask_testBit (B : ℕ) (cs : List ℕ) (c : ℕ) (hc : c ∈ cs) :
    (colMask B cs).testBit (B * c + (B - 1)) = true :=
  colMaskAcc_testBit B cs 0 _ (Or.inr ⟨c, hc, rfl⟩)

theorem bias_eq (B G : ℕ) (hB : 1 ≤ B) :
    (bias B G : ℤ) = ∑ c ∈ range G, (2 : ℤ) ^ (B - 1) * (p2 B) ^ c := by
  unfold bias
  have h2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  rw [pow_mul, ← Nat.geomSum_eq h2 G]
  push_cast [p2, mul_sum]
  rfl

theorem mask_sound (B G : ℕ) (hB : 2 ≤ B) (r : ℕ → ℤ) (hr : ∀ c < G, |r c| < 2 ^ (B - 1))
    (cols : List ℕ) (hcols : ∀ c ∈ cols, c < G)
    (h : colsNonneg B G (colMask B cols) (∑ c ∈ range G, r c * (p2 B) ^ c) = true) :
    ∀ c ∈ cols, 0 ≤ r c := by
  intro c hc
  have hB2 : (2 : ℤ) ^ B = 2 * 2 ^ (B - 1) := by
    rw [← pow_succ']; congr 1; omega
  set e : ℕ → ℕ := fun c => (r c + 2 ^ (B - 1)).toNat with he_def
  have he : ∀ c < G, ((e c : ℕ) : ℤ) = r c + 2 ^ (B - 1) := fun c hc' =>
    Int.toNat_of_nonneg (by have := hr c hc'; rw [abs_lt] at this; linarith)
  have heB : ∀ c < G, e c < 2 ^ B := by
    intro c hc'
    have h1 := hr c hc'
    rw [abs_lt] at h1
    have h2 := he c hc'
    zify
    rw [h2, hB2]
    linarith
  have hsum : (∑ c ∈ range G, r c * (p2 B) ^ c) + (bias B G : ℤ) =
      ((∑ c ∈ range G, e c * 2 ^ (B * c) : ℕ) : ℤ) := by
    rw [bias_eq B G (by omega), ← sum_add_distrib]
    push_cast
    refine sum_congr rfl fun c hc' => ?_
    rw [he c (mem_range.1 hc')]
    simp only [p2, pow_mul]
    push_cast
    ring
  unfold colsNonneg at h
  rw [hsum, Int.toNat_natCast] at h
  have hbit := colMask_testBit B cols c hc
  have hset : (∑ c ∈ range G, e c * 2 ^ (B * c)).testBit (B * c + (B - 1)) = true := by
    have h' := congrArg (fun m => m.testBit (B * c + (B - 1))) (beq_iff_eq.1 h)
    simp only [Nat.testBit_and, hbit, Bool.and_true] at h'
    exact h'
  rw [testBit_pack B (by omega) G e heB c (hcols c hc)] at hset
  have h3 := of_decide_eq_true hset
  have h4 := he c (hcols c hc)
  have h5 : ((2 ^ (B - 1) : ℕ) : ℤ) ≤ ((e c : ℕ) : ℤ) := by exact_mod_cast h3
  push_cast at h5
  linarith

end Bound27.Check
