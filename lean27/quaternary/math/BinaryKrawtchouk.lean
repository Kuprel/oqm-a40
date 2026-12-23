import Mathlib.Tactic

/-! # Counting a binary character on a Hamming sphere -/

namespace Theory.HermitianCode
open Finset

def kraw (n w r : ℕ) : ℤ :=
  ∑ j ∈ range (r+1), (-1)^j * ((w.choose j : ℤ) * (n-w).choose (r-j))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_intersection_fiber (S : Finset ι) {r j : ℕ} (hj : j ≤ r) :
    ((univ.powersetCard r).filter fun T => (T ∩ S).card = j).card =
      S.card.choose j * (Fintype.card ι - S.card).choose (r-j) := by
  have h : ((univ.powersetCard r).filter fun T => (T ∩ S).card = j).card =
      (S.powersetCard j ×ˢ (Sᶜ).powersetCard (r-j)).card := by
    refine card_bij (fun T _ => (T ∩ S,T \ S)) ?_ ?_ ?_
    · intro T hT
      obtain ⟨ht,he⟩ := mem_filter.mp hT
      have hd := (mem_powersetCard.mp ht).2
      have hq := card_inter_add_card_sdiff T S
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
        mem_powersetCard.mpr ⟨by intro x hx; simpa using (mem_sdiff.mp hx).2,by dsimp; omega⟩⟩
    · intro T _ V _ e
      obtain ⟨hi,hu⟩ := Prod.mk.inj e
      ext i
      have p := Finset.ext_iff.mp hi i
      have q := Finset.ext_iff.mp hu i
      simp only [mem_inter,mem_sdiff] at p q
      tauto
    · rintro ⟨T,V⟩ h
      obtain ⟨ht,hv⟩ := mem_product.mp h
      obtain ⟨ht,hct⟩ := mem_powersetCard.mp ht
      obtain ⟨hv,hcv⟩ := mem_powersetCard.mp hv
      have hd : Disjoint T V := disjoint_left.mpr fun i hi hv' =>
        (mem_compl.mp (hv hv')) (ht hi)
      have h1 : (T ∪ V) ∩ S = T := by
        ext i
        simp only [mem_inter,mem_union]
        exact ⟨fun p => p.1.resolve_right (fun hv' => mem_compl.mp (hv hv') p.2),
          fun h => ⟨Or.inl h,ht h⟩⟩
      have h2 : (T ∪ V) \ S = V := by
        ext i
        simp only [mem_sdiff,mem_union]
        exact ⟨fun p => p.1.resolve_left (fun h => p.2 (ht h)),
          fun h => ⟨Or.inr h,mem_compl.mp (hv h)⟩⟩
      refine ⟨T ∪ V,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
          by rw [h1];exact hct⟩,Prod.ext h1 h2⟩
      rw [card_union_of_disjoint hd,hct,hcv];omega
  simpa only [card_product,card_powersetCard,card_compl] using h

theorem character_sum (S : Finset ι) (r : ℕ) :
    (∑ T ∈ univ.powersetCard r, (-1:ℤ)^(T ∩ S).card) = kraw (Fintype.card ι) S.card r := by
  have maps : ∀ T ∈ univ.powersetCard r, (T ∩ S).card ∈ range (r+1) := by
    intro T hT
    rw [mem_range]
    exact Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hT).2)
  rw [← sum_fiberwise_of_maps_to' (g:=fun T => (T ∩ S).card) maps (fun j => (-1:ℤ)^j),kraw]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_const,nsmul_eq_mul,card_intersection_fiber S (Nat.le_of_lt_succ (mem_range.mp hj)),
    Nat.cast_mul,mul_comm]

end Theory.HermitianCode
