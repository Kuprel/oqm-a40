import A40.Rotations

/-!
# Exact test for a circuit certificate

The test consumes a list of quarter turns and sums only over the four
logical cosets. All intermediate values are finite data or integers.
-/
open A40.ManyBitPauli UnsolvedTargets
namespace A40
variable {m n : ℕ}

def Pair.plus (p q : Pair) : Pair := ⟨p.a+q.a,p.b+q.b⟩

theorem Pair.value_plus (p q : Pair) : (p.plus q).value = p.value + q.value := by
  simp only [Pair.value,Pair.plus,Int.cast_add]
  ring

def cube : (k : ℕ) → (Bits k → Pair) → Pair
  | 0,f => f 0
  | k+1,f => (cube k (fun x => f (Fin.cons 0 x))).plus (cube k (fun x => f (Fin.cons 1 x)))

theorem cube_eq (k : ℕ) (f : Bits k → Pair) :
    (cube k f).value = ∑ x : Bits k, (f x).value := by
  induction k with
  | zero =>
    rw [cube,Fintype.sum_unique]; congr 2; exact Subsingleton.elim _ _
  | succ k ih =>
    rw [cube,Pair.value_plus,ih,ih]
    let e : Fin 2 × Bits k ≃ Bits (k+1) := Fin.consEquiv (fun _ : Fin (k+1) => Fin 2)
    rw [← Equiv.sum_comp e (fun x => (f x).value), Fintype.sum_prod_type,Fin.sum_univ_two]
    rfl

def evaluate : List (Labels n) → Labels n → Bool → Labels n × Bool
  | [], s, b => (s,b)
  | p::ps,s,b => evaluate ps ((turn p).image s) (b ^^ (turn p).minus s)

theorem evaluate_eq (ps : List (Labels n)) (s : Labels n) (b : Bool) :
    evaluate ps s b = ((circuit ps).image s, b ^^ (circuit ps).minus s) := by
  induction ps generalizing s b with
  | nil => simp [evaluate,circuit]
  | cons p ps ih => rw [evaluate,ih,circuit]; simp only [thenDo,Bool.xor_assoc]

def score (ps : List (Labels (m+1))) (a : Fin 4) : Pair :=
  cube m fun x =>
    let v := evaluate ps (label a x) false
    term (m+1-weight v.1) (if v.2 then -1 else 1)

theorem score_eq (ps : List (Labels (m+1))) (a : Fin 4) :
    (score ps a).value = coset (circuit ps) a := by
  rw [score,cube_eq,coset]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [evaluate_eq,value_term,contribution]

def combined (ps : List (Labels (m+1))) : Pair :=
  ((score ps 1).plus (score ps 2)).plus (score ps 3)

def verify (ps : List (Labels (m+1))) : Bool :=
  pass (combined ps) (score ps 0)

theorem verify_iff (ps : List (Labels (m+1))) : verify ps = true ↔ beats (circuit ps) := by
  simp only [verify,pass,Bool.and_eq_true,Pair.positive_iff,Pair.value_delta,
    combined,Pair.value_plus,score_eq,sub_pos,beats]

theorem certified (ps : List (Labels (m+1))) (h : verify ps = true) :
    magicStateThreshold := circuit_wins ps ((verify_iff ps).mp h)

#print axioms certified
end A40
