import math.CodeOverlaps

/-! # Repeated restrictions on words of weights four and six -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

omit [DecidableEq ι] in
theorem self_agree (x : ι → Letter) : agree x x = supp x := by ext; simp

theorem Isotropic.four_collisions (h : Isotropic C) (h2 : count C 2 = 0) :
    collisions (shell C 4) = 4 * (count C 4 : ℤ) := by
  have one (x : ι → Letter) (hx : x ∈ shell C 4) :
      (∑ y ∈ shell C 4, ((agree x y).card.choose 3 : ℤ)) = 4 := by
    obtain ⟨cx,wx⟩ := in_shell.mp hx
    rw [sum_eq_single_of_mem x hx]
    · rw [self_agree,show (supp x).card = 4 from wx];decide
    intro y hy hn
    obtain ⟨cy,wy⟩ := in_shell.mp hy
    have := (h.distance h2 cx cy hn.symm).1
    have := weight_sum x y
    have := card_le_card (agree_sub x y)
    rw [Nat.choose_eq_zero_of_lt (by omega : (agree x y).card < 3),Nat.cast_zero]
  rw [collisions,sum_congr rfl one,sum_const,nsmul_eq_mul,shell_card,mul_comm]

/-- The contribution of the translate by `b` to repeated restrictions of `x`. -/
def repeats (x b : ι → Letter) : ℤ :=
  if weight (x+b) = 6 then ((6-(overlap x b).card).choose 3 : ℤ) else 0

theorem Isotropic.six_difference (h : Isotropic C) (h2 : count C 2 = 0)
    {x y : ι → Letter} (hx : x ∈ shell C 6) (hy : y ∈ shell C 6)
    (hn : x ≠ y) (hc : 3 ≤ (agree x y).card) : x+y ∈ shell C 4 := by
  obtain ⟨cx,wx⟩ := in_shell.mp hx
  obtain ⟨cy,wy⟩ := in_shell.mp hy
  obtain ⟨d,e⟩ := h.distance h2 cx cy hn
  have := weight_sum x y
  have := card_le_card (agree_sub x y)
  have := h.triple_mismatch cx cy
  exact in_shell.mpr ⟨C.add_mem cx cy,by omega⟩

theorem repeats_sum {x y : ι → Letter} (wx : weight x = 6) (wy : weight y = 6) :
    repeats x (x+y) = (agree x y).card.choose 3 := by
  have e : x+(x+y) = y := by funext i; simp [← add_assoc,twice]
  have he : agree x y = supp x \ supp (x+y) := by ext; simp [plus_zero]
  have ht := card_inter_add_card_sdiff (supp x) (supp (x+y))
  rw [show (supp x).card = 6 from wx] at ht
  rw [repeats,e,if_pos wy,he,overlap,show 6 - #(supp x ∩ supp (x+y)) =
    #(supp x \ supp (x+y)) by omega]

theorem Isotropic.six_row (h : Isotropic C) (h2 : count C 2 = 0)
    {x : ι → Letter} (hx : x ∈ shell C 6) :
    (∑ y ∈ shell C 6, ((agree x y).card.choose 3 : ℤ)) ≤
      20 + ∑ b ∈ shell C 4, repeats x b := by
  let s := ((shell C 6).erase x).filter fun y => 3 ≤ (agree x y).card
  have wx := (in_shell.mp hx).2
  have incl : s.image (x+·) ⊆ shell C 4 := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact h.six_difference h2 hx hy hne.symm hc
  rw [← add_sum_erase _ _ hx,self_agree,show (supp x).card = 6 from wx,
    show ((Nat.choose 6 3):ℤ) = 20 by decide]
  apply add_le_add_right
  calc
    _ = ∑ y ∈ s, ((agree x y).card.choose 3 : ℤ) := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro y hy hn
      have lt : (agree x y).card < 3 := lt_of_not_ge fun hc => hn (mem_filter.mpr ⟨hy,hc⟩)
      rw [Nat.choose_eq_zero_of_lt lt,Nat.cast_zero]
    _ = ∑ b ∈ s.image (x+·), repeats x b := by
      rw [sum_image (fun _ _ _ _ he => add_left_cancel he)]
      exact sum_congr rfl fun y hy => (repeats_sum wx
        (in_shell.mp (mem_erase.mp (mem_filter.mp hy).1).2).2).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl fun b _ _ => by
      unfold repeats;split <;> positivity

end
end Theory.HermitianCode
