import math.ShortCollisions

/-! # Average collision count over the three rotations of a word -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι]

theorem supp_scale (b : ι → Letter) {a : Letter} (ha : a ≠ 0) :
    supp (a • b) = supp b := by ext; simp [ha]

theorem weight_scale (b : ι → Letter) {a : Letter} (ha : a ≠ 0) :
    weight (a • b) = weight b := congrArg card (supp_scale b ha)

variable [DecidableEq ι]

theorem overlap_scale (x b : ι → Letter) {a : Letter} (ha : a ≠ 0) :
    overlap x (a • b) = overlap x b := by rw [overlap,supp_scale b ha]; rfl

theorem sum_rot (C : Code ι) (w : ℕ) (f : (ι → Letter) → ℤ) :
    (∑ b ∈ shell C w, f (rot • b)) = ∑ b ∈ shell C w, f b := by
  refine sum_bij (fun b _ => rot • b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    obtain ⟨hb,hw⟩ := in_shell.mp hb
    exact in_shell.mpr ⟨C.smul_mem _ hb,(weight_scale _ rot_ne).trans hw⟩
  · intro b _ c _ h
    exact funext fun i => mul_left_cancel₀ rot_ne (congrFun h i)
  · intro b hb
    obtain ⟨hb,hw⟩ := in_shell.mp hb
    refine ⟨rot⁻¹ • b,in_shell.mpr ⟨C.smul_mem _ hb,
      (weight_scale _ (inv_ne_zero rot_ne)).trans hw⟩,?_⟩
    rw [smul_smul,mul_inv_cancel₀ rot_ne,one_smul]

variable {x b : ι → Letter}

theorem exclusive_repeat (wx : weight x = 6) (wb : weight b = 4)
    (hk : (overlap x b).card = 2) (hw : weight (x+b) = 6)
    (hr : weight (x + rot • b) = 6) : False := by
  have he : agree x b = overlap x b := by
    have := weight_sum x b
    exact eq_of_subset_of_card_le (agree_sub x b) (by omega)
  have hf : agree x (rot • b) = overlap x b := by
    have e := weight_sum x (rot • b)
    rw [overlap_scale _ _ rot_ne,weight_scale _ rot_ne] at e
    have h := agree_sub x (rot • b)
    rw [overlap_scale _ _ rot_ne] at h
    exact eq_of_subset_of_card_le h (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (overlap x b).card by omega)
  have u := (in_agree.mp (he.symm ▸ hi : i ∈ agree x b)).2
  have v := (in_agree.mp (hf.symm ▸ hi : i ∈ agree x (rot • b))).2
  have h : rot * b i = 1 * b i := v.symm.trans (u.trans (one_mul _).symm)
  exact (by decide +kernel : rot ≠ 1) (mul_right_cancel₀ (in_overlap.mp hi).2 h)

theorem three_repeats (wx : weight x = 6) (wb : weight b = 4) :
    repeats x b + repeats x (rot • b) + repeats x (rot • (rot • b)) ≤
      if (overlap x b).card = 4 then 0 else 4 := by
  have wr := (weight_scale b rot_ne).trans wb
  have wrr := (weight_scale (rot • b) rot_ne).trans wr
  have k := card_le_card (show overlap x b ⊆ supp b from inter_subset_right)
  rw [show (supp b).card = 4 from wb] at k
  simp only [repeats,overlap_scale _ _ rot_ne]
  by_cases hk : (overlap x b).card < 2
  · have ne {c : ι → Letter} (wc : weight c = 4) (h : overlap x c = overlap x b) :
        weight (x+c) ≠ 6 := by
      have u := weight_sum x c
      have v := card_le_card (agree_sub x c)
      rw [h] at u v
      omega
    simp [ne wb rfl,ne wr (overlap_scale _ _ rot_ne),
      ne wrr (by simp only [overlap_scale _ _ rot_ne]),show (overlap x b).card ≠ 4 by omega]
  rcases (show (overlap x b).card = 2 ∨ (overlap x b).card = 3 ∨
      (overlap x b).card = 4 by omega) with h|h|h
  · have e := exclusive_repeat wx wb h
    have f := exclusive_repeat wx wr ((congrArg card (overlap_scale x b rot_ne)).trans h)
    have g := exclusive_repeat wx wrr (by simp only [overlap_scale _ _ rot_ne,h])
    rw [smul_smul,smul_smul,show rot * (rot * rot) = 1 by decide +kernel,one_smul,← smul_smul] at g
    rw [h]
    norm_num [Nat.choose]
    split_ifs <;> grind
  · rw [h]
    norm_num [Nat.choose]
    split_ifs <;> decide
  · rw [h]
    norm_num [Nat.choose]

end
end Theory.HermitianCode
