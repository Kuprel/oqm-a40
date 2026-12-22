import A40.Five
import A40.Composition

/-!
# The five-input map at every axial input

Obtain the two polynomials by kernel computation of the signed weights
of the actual nine-turn decoder. A pair records a weight and a minus bit.
-/
open A40.ManyBitPauli
namespace A40

def axial (x : ℝ) (a : Fin 4) : ℝ := if a = 0 then 1 else x

theorem axial_product {n : ℕ} (s : Labels n) (x : ℝ) :
    ∏ i, axial x (s i) = x ^ weight s := by
  rw [weight,← Finset.prod_const,Finset.prod_filter]
  simp [axial]

namespace Five

def collect : (m : ℕ) → (Bits m → ℕ × Bool) → List (ℕ × Bool)
  | 0,g => [g 0]
  | m+1,g => collect m (fun x => g (Fin.cons 0 x)) ++ collect m (fun x => g (Fin.cons 1 x))

theorem collect_sum (m : ℕ) (g : Bits m → ℕ × Bool) (v : ℕ × Bool → ℝ) :
    ((collect m g).map v).sum = ∑ x, v (g x) := by
  induction m with
  | zero =>
    rw [collect,List.map_singleton,List.sum_singleton,Fintype.sum_unique]
    congr 2
    exact Subsingleton.elim _ _
  | succ m ih =>
    rw [collect,List.map_append,List.sum_append,ih,ih]
    let e : Fin 2 × Bits m ≃ Bits (m+1) := Fin.consEquiv (fun _ : Fin (m+1) => Fin 2)
    rw [← Equiv.sum_comp e (fun x => v (g x)),Fintype.sum_prod_type,Fin.sum_univ_two]
    rfl

def signedWeights (a : Fin 4) :=
  collect 4 fun x =>
    let v := evaluate axes (label a x) false
    (weight v.1,v.2)

def z : ℕ × Bool := (0,false)
def f : ℕ × Bool := (4,false)
def p : ℕ × Bool := (3,false)
def q : ℕ × Bool := (5,true)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
theorem weights :
    signedWeights 0 = [z,f,f,f, f,f,f,f, f,f,f,f, f,f,f,f] ∧
    signedWeights 1 = [q,p,p,p, p,q,p,p, p,q,q,q, p,q,p,p] ∧
    signedWeights 2 = [q,p,p,q, p,p,q,q, p,p,p,p, q,p,q,p] ∧
    signedWeights 3 = [q,q,q,p, q,p,p,p, q,p,p,p, p,p,p,q] := by
  decide +kernel

noncomputable section
def termAt (x : ℝ) (w : ℕ × Bool) := Blocks.sign w.2 * x ^ w.1

theorem evaluate_map (a : Fin 4) (x : ℝ) :
    transform (circuit axes) (fun _ => axial x) a =
      ((signedWeights a).map (termAt x)).sum := by
  rw [signedWeights,collect_sum,transform]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [evaluate_eq,termAt,axial_product]

def denom (x : ℝ) := 1 + 15*x^4
def numer (x : ℝ) := 10*x^3 - 6*x^5

theorem polynomials (x : ℝ) (a : Fin 4) :
    transform (circuit axes) (fun _ => axial x) a = if a = 0 then denom x else numer x := by
  obtain ⟨h0,h1,h2,h3⟩ := weights
  rw [evaluate_map]
  fin_cases a <;>
    simp [h0,h1,h2,h3,termAt,z,f,p,q,Blocks.sign,denom,numer] <;> ring

theorem growth (x : ℝ) : numer x - x*denom x = x * (7*x^2-1) * (1-3*x^2) := by
  unfold numer denom
  ring

#print axioms polynomials
end
end Five
end A40
