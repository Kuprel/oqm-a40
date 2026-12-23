import math.TripleComponent
import math.PhaseCollisions

/-! # Restrictions to triples and collisions -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

def patternColor (p : Letter × Letter × Letter) := p.1*p.2.1*p.2.2

theorem nine_patterns : ∀ a : Letter,
    #(univ.filter fun q => a ≠ 0 ∧ a = patternColor q) ≤ 9 := by
  decide +kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def agree (x y : ι → Letter) := (supp x).filter fun i => x i = y i

omit [DecidableEq ι] in
@[simp] theorem in_agree {x y : ι → Letter} {i : ι} :
    i ∈ agree x y ↔ x i ≠ 0 ∧ x i = y i := by simp [agree]

def component (F : Finset (ι → Letter)) (T : Finset ι) : Eis :=
  ∑ x ∈ F, phase x T

theorem component_bound (F : Finset (ι → Letter)) {T : Finset ι} (ht : T.card = 3) :
    (component F T).norm ≤
    9 * ∑ x ∈ F, ∑ y ∈ F, if T ⊆ agree x y then (1:ℤ) else 0 := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp ht
  let g (x : ι → Letter) := (x i,x j,x k)
  have eq (x : ι → Letter) : phase x {i,j,k} = color (patternColor (g x)) := by
    simp [phase,hij,hik,hjk,patternColor,g,color_mul,mul_assoc]
  have sub (x y : ι → Letter) :
      {i,j,k} ⊆ agree x y ↔ patternColor (g x) ≠ 0 ∧ g x = g y := by
    simp [insert_subset_iff,patternColor,g]
    tauto
  simp only [component,eq,sub]
  exact phase_collision F g patternColor 9 fun _ => nine_patterns _

theorem triple_count (S : Finset ι) :
    (∑ T ∈ triples ι, if T ⊆ S then (1:ℤ) else 0) = S.card.choose 3 := by
  have eq : (triples ι).filter (fun T => T ⊆ S) = S.powersetCard 3 := by
    ext T
    simp [triples,and_comm]
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]

def collisions (F : Finset (ι → Letter)) : ℤ :=
  ∑ x ∈ F, ∑ y ∈ F, ((agree x y).card.choose 3 : ℤ)

theorem triple_energy (F : Finset (ι → Letter)) :
    (∑ T ∈ triples ι, (component F T).norm) ≤ 9 * collisions F := by
  have h := sum_le_sum (s:=triples ι) fun T hT =>
    component_bound F (mem_powersetCard.mp hT).2
  refine h.trans_eq ?_
  rw [← mul_sum,sum_comm,collisions]
  congr 1
  exact sum_congr rfl fun x _ => by rw [sum_comm];simp only [triple_count]

end
end Theory.HermitianCode
