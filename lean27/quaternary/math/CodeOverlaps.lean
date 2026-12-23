import math.TripleRestrictions

/-! # Distance and support intersections in self-orthogonal codes -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] {C : Code ι} {x y : ι → Letter}

theorem plus_zero : ∀ a b : Letter, a+b = 0 ↔ a = b := by decide +kernel

theorem same_zero (e : weight x = 0) : x = 0 := by
  funext i
  have : i ∉ supp x := by rw [show supp x = ∅ from card_eq_zero.mp e]; simp
  simpa using this

theorem Isotropic.distance (h : Isotropic C) (h2 : count C 2 = 0)
    (hx : x ∈ C) (hy : y ∈ C) (e : x ≠ y) :
    4 ≤ weight (x+y) ∧ 2 * (weight (x+y) / 2) = weight (x+y) := by
  have hw := C.add_mem hx hy
  have hv : 2 * (weight (x+y) / 2) = weight (x+y) := even_weight h ⟨_,hw⟩
  have hn : weight (x+y) ≠ 0 := by
    intro he
    exact e (funext fun i => (plus_zero _ _).mp (congrFun (same_zero he) i))
  have ht : weight (x+y) ≠ 2 := by
    intro he
    have hi : (⟨x+y,hw⟩ : C) ∈ univ.filter fun z : C => weight z.val = 2 :=
      mem_filter.mpr ⟨mem_univ _,he⟩
    unfold count at h2
    rw [card_eq_zero.mp h2] at hi
    exact notMem_empty _ hi
  exact ⟨by omega,hv⟩

variable [DecidableEq ι]

def shell (C : Code ι) (w : ℕ) : Finset (ι → Letter) :=
  (univ.filter fun x : C => weight x.val = w).image Subtype.val

@[simp] theorem in_shell {w : ℕ} : x ∈ shell C w ↔ x ∈ C ∧ weight x = w := by
  simp [shell,and_comm]

@[simp] theorem shell_card (C : Code ι) (w : ℕ) : (shell C w).card = count C w := by
  rw [shell,card_image_of_injective _ Subtype.val_injective,count]
  congr 3
  exact Subsingleton.elim _ _

def overlap (x y : ι → Letter) := supp x ∩ supp y

@[simp] theorem in_overlap {i : ι} : i ∈ overlap x y ↔ x i ≠ 0 ∧ y i ≠ 0 := by
  simp [overlap]

theorem agree_sub (x y : ι → Letter) : agree x y ⊆ overlap x y := by
  intro i hi
  obtain ⟨hne,he⟩ := in_agree.mp hi
  exact in_overlap.mpr ⟨hne,he ▸ hne⟩

theorem weight_sum (x y : ι → Letter) :
    weight (x+y) + (agree x y).card + (overlap x y).card = weight x + weight y := by
  have hu : supp (x+y) ∪ agree x y = supp x ∪ supp y := by
    ext i
    simp only [mem_union,in_supp,in_agree,Pi.add_apply,ne_eq,plus_zero]
    by_cases h : x i = y i <;> simp [h]
    grind
  have hd : Disjoint (supp (x+y)) (agree x y) := by
    rw [disjoint_left]
    exact fun i hi hk => in_supp.mp hi ((plus_zero _ _).mpr (in_agree.mp hk).2)
  change (supp (x+y)).card + _ + _ = _ + _
  rw [← card_union_of_disjoint hd,hu,overlap,card_union_add_card_inter]
  rfl

theorem inner_overlap (x y : ι → Letter) :
    inner x y = ∑ i ∈ overlap x y, (x i)^2*y i := by
  apply (sum_subset (subset_univ _) ?_).symm
  intro i _ hn
  by_cases hi : x i = 0
  · simp [hi]
  · simp [(show y i = 0 by by_contra he; exact hn (in_overlap.mpr ⟨hi,he⟩))]

theorem Isotropic.triple_mismatch (h : Isotropic C) (hx : x ∈ C) (hy : y ∈ C)
    (ht : (overlap x y).card = 3) : (agree x y).card < 3 := by
  by_contra! he
  have eq := eq_of_subset_of_card_le (agree_sub x y) (ht.le.trans he)
  have hi := h _ hx _ hy
  rw [inner_overlap] at hi
  have e : (∑ i ∈ overlap x y, (x i)^2*y i) = ∑ _i ∈ overlap x y, (1:Letter) := by
    refine sum_congr rfl fun i hi => ?_
    rw [← eq] at hi
    obtain ⟨hne,hxy⟩ := in_agree.mp hi
    rw [← hxy]
    exact (show ∀ a : Letter, a ≠ 0 → a^2*a = 1 by decide +kernel) _ hne
  rw [e,sum_const,ht] at hi
  exact (by decide +kernel : (3:ℕ) • (1:Letter) ≠ 0) hi

end
end Theory.HermitianCode
