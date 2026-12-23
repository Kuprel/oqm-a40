import Bound27.CheckSem
import Bound27.CheckSoundKraw

/-!
# The coefficient vectors of the checker

`kcoef` lists Krawtchouk numbers, `outer` is the mixed-radix outer product,
so `kvec` and `ivec` list `kprod` and the indicator of a key at every
position, and `horner` evaluates a coefficient list.
-/

namespace Bound27.Check
open Theory.HermitianCode Finset Polynomial

/-! ## List helpers -/

theorem getD_append_left' {l l' : List ℤ} {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (l l' : List ℤ) (i : ℕ) :
    (l ++ l').getD (l.length + i) 0 = l'.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem getD_map_int (c : List ℕ) (t : ℕ) :
    (c.map Int.ofNat).getD t 0 = ((c.getD t 0 : ℕ) : ℤ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c[t]? <;> simp

theorem getD_zipWith {α β γ : Type*} (f : α → β → γ) (a : α) (b : β) (c : γ) :
    ∀ (l : List α) (l' : List β) (i : ℕ), i < l.length → i < l'.length →
      (List.zipWith f l l').getD i c = f (l.getD i a) (l'.getD i b)
  | [], _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: l, _ :: l', i+1, h1, h2 => by
      simp only [List.zipWith_cons_cons, List.getD_cons_succ]
      exact getD_zipWith f a b c l l' i (by simpa using h1) (by simpa using h2)

/-! ## `mulLin` and `kcoef` -/

theorem zipWith_shift (c b : ℤ) : ∀ (p : List ℤ) (i : ℕ),
    (List.zipWith (· + ·) (p ++ [0]) (b :: p.map (c * ·))).getD i 0 =
      p.getD i 0 + (if i = 0 then b else c * p.getD (i-1) 0)
  | [], 0 => by simp
  | [], i+1 => by simp
  | a :: p, 0 => by simp
  | a :: p, i+1 => by
      simp only [List.cons_append, List.map_cons, List.zipWith_cons_cons, List.getD_cons_succ]
      rw [zipWith_shift c (c * a) p i]
      rcases i with _ | i <;> simp

theorem mulLin_getD (c : ℤ) (p : List ℤ) (i : ℕ) :
    (mulLin c p).getD i 0 = p.getD i 0 + (if i = 0 then 0 else c * p.getD (i-1) 0) :=
  zipWith_shift c 0 p i

theorem mulLin_length (c : ℤ) (p : List ℤ) : (mulLin c p).length = p.length + 1 := by
  simp [mulLin]

/-- `l` lists the coefficients of `P`. -/
def Rep (l : List ℤ) (P : ℤ[X]) : Prop := ∀ i, l.getD i 0 = P.coeff i

theorem rep_mulLin {l : List ℤ} {P : ℤ[X]} (h : Rep l P) (c : ℤ) :
    Rep (mulLin c l) ((1 + C c * X) * P) := by
  intro i
  rw [mulLin_getD, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, h i]
  rcases i with _ | i
  · simp
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, coeff_X_mul, h i]

theorem rep_iter {l : List ℤ} {P : ℤ[X]} (h : Rep l P) (c : ℤ) :
    ∀ m, Rep ((mulLin c)^[m] l) ((1 + C c * X) ^ m * P)
  | 0 => by simpa using h
  | m+1 => by
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact rep_mulLin (rep_iter h c m) c

theorem length_iter (c : ℤ) (l : List ℤ) : ∀ m, ((mulLin c)^[m] l).length = l.length + m
  | 0 => rfl
  | m+1 => by rw [Function.iterate_succ_apply', mulLin_length, length_iter c l m]; rfl

theorem rep_one : Rep [1] 1 := by
  intro i
  rcases i with _ | i <;> simp [coeff_one]

theorem kcoef_rep (c : ℤ) (n u : ℕ) :
    Rep (kcoef c n u) ((1 + C (-1) * X) ^ u * (1 + C c * X) ^ (n - u)) := by
  have := rep_iter (rep_iter rep_one c (n - u)) (-1) u
  unfold kcoef
  simpa only [mul_one] using this

theorem kcoef_length {n u : ℕ} (c : ℤ) (h : u ≤ n) : (kcoef c n u).length = n + 1 := by
  unfold kcoef
  rw [length_iter, length_iter]
  simp; omega

theorem kcoef3_getD (n u j : ℕ) : (kcoef 3 n u).getD j 0 = kraw4 n u j := by
  rw [kcoef_rep 3 n u j, kraw4_eq_coeff]

theorem kcoef1_getD (n u j : ℕ) : (kcoef 1 n u).getD j 0 = kraw n u j := by
  rw [kcoef_rep 1 n u j, kraw_eq_coeff]

/-! ## `outer`, `kvec`, `ivec` -/

theorem outer_length (a : List ℤ) : ∀ b : List ℤ, (outer a b).length = a.length * b.length
  | [] => by simp [outer]
  | y :: b => by
      have := outer_length a b
      simp only [outer, List.flatMap_cons, List.length_append, List.length_map] at this ⊢
      rw [this, List.length_cons]; ring

theorem outer_getD (a : List ℤ) : ∀ (b : List ℤ) (i j : ℕ), i < a.length →
    (outer a b).getD (i + a.length * j) 0 = a.getD i 0 * b.getD j 0
  | [], i, j, _ => by simp [outer]
  | y :: b, i, 0, hi => by
      simp only [outer, List.flatMap_cons, mul_zero, add_zero, List.getD_cons_zero]
      rw [getD_append_left' (by simpa using hi)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases a[i]? <;> simp
  | y :: b, i, j+1, hi => by
      have e : i + a.length * (j+1) = (a.map (· * y)).length + (i + a.length * j) := by
        simp only [List.length_map]; ring
      have := outer_getD a b i j hi
      simp only [outer, List.flatMap_cons, List.getD_cons_succ] at this ⊢
      rw [e, getD_append_right', this]

/-- A key fits the groups: same length, each entry at most the group size. -/
def Fits (dims u : List ℕ) : Prop := List.Forall₂ (· ≤ ·) u dims

theorem fits_of_keyOK : ∀ {dims u : List ℕ}, keyOK dims u = true → Fits dims u
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp [keyOK] at h
  | _ :: _, [], h => by simp [keyOK] at h
  | n :: ns, a :: as, h => by
      simp only [keyOK, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq, Nat.add_right_cancel_iff] at h
      exact List.Forall₂.cons h.2.1 (fits_of_keyOK (by simp [keyOK, h.1, h.2.2]))

theorem kvec_spec (c : ℤ) (K : ℕ → ℕ → ℕ → ℤ) (hK : ∀ n u j, (kcoef c n u).getD j 0 = K n u j) :
    ∀ (dims u : List ℕ), Fits dims u → (kvec c dims u).length = numPos dims ∧
      ∀ J < numPos dims, (kvec c dims u).getD J 0 = kprod K dims u (posDigits dims J)
  | [], [], _ => ⟨rfl, fun J hJ => by
      simp only [numPos, Nat.lt_one_iff] at hJ; subst hJ; rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | n :: ns, a :: as, h => by
      obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
      obtain ⟨ihl, ihg⟩ := kvec_spec c K hK ns as h2
      have hl : (kcoef c n a).length = n + 1 := kcoef_length c h1
      refine ⟨?_, fun J hJ => ?_⟩
      · simp only [kvec, outer_length, ihl, hl, numPos]
      · simp only [numPos] at hJ
        have hJ' : J / (n+1) < numPos ns := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
        have hm : J % (n+1) < (kcoef c n a).length := by rw [hl]; exact Nat.mod_lt _ (by omega)
        calc (kvec c (n :: ns) (a :: as)).getD J 0
            = (outer (kcoef c n a) (kvec c ns as)).getD
                (J % (n+1) + (kcoef c n a).length * (J / (n+1))) 0 := by
              rw [hl, Nat.mod_add_div]; rfl
          _ = K n a (J % (n+1)) * kprod K ns as (posDigits ns (J / (n+1))) := by
              rw [outer_getD _ _ _ _ hm, hK, ihg _ hJ']
          _ = kprod K (n :: ns) (a :: as) (posDigits (n :: ns) J) := rfl

theorem kvec3_spec (dims u : List ℕ) (h : Fits dims u) :
    (kvec 3 dims u).length = numPos dims ∧
      ∀ J < numPos dims, (kvec 3 dims u).getD J 0 = kprod kraw4 dims u (posDigits dims J) :=
  kvec_spec 3 kraw4 kcoef3_getD dims u h

theorem kvec1_spec (dims u : List ℕ) (h : Fits dims u) :
    (kvec 1 dims u).length = numPos dims ∧
      ∀ J < numPos dims, (kvec 1 dims u).getD J 0 = kprod kraw dims u (posDigits dims J) :=
  kvec_spec 1 kraw kcoef1_getD dims u h

theorem unitVec_length (n u : ℕ) : (unitVec n u).length = n + 1 := by simp [unitVec]

theorem unitVec_getD {n u i : ℕ} (h : i < n + 1) :
    (unitVec n u).getD i 0 = if i = u then 1 else 0 := by
  simp [unitVec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]

theorem ivec_spec : ∀ (dims u : List ℕ), u.length = dims.length →
    (ivec dims u).length = numPos dims ∧
      ∀ J < numPos dims, (ivec dims u).getD J 0 = if u = posDigits dims J then 1 else 0
  | [], [], _ => ⟨rfl, fun J hJ => by
      simp only [numPos, Nat.lt_one_iff] at hJ; subst hJ; rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | n :: ns, a :: as, h => by
      obtain ⟨ihl, ihg⟩ := ivec_spec ns as (by simpa using h)
      have hl : (unitVec n a).length = n + 1 := unitVec_length n a
      refine ⟨?_, fun J hJ => ?_⟩
      · simp only [ivec, outer_length, ihl, hl, numPos]
      · simp only [numPos] at hJ
        have hJ' : J / (n+1) < numPos ns := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
        have hm' : J % (n+1) < n + 1 := Nat.mod_lt _ (by omega)
        have hm : J % (n+1) < (unitVec n a).length := by rw [hl]; exact hm'
        calc (ivec (n :: ns) (a :: as)).getD J 0
            = (outer (unitVec n a) (ivec ns as)).getD
                (J % (n+1) + (unitVec n a).length * (J / (n+1))) 0 := by
              rw [hl, Nat.mod_add_div]; rfl
          _ = (if J % (n+1) = a then 1 else 0) *
                (if as = posDigits ns (J / (n+1)) then 1 else 0) := by
              rw [outer_getD _ _ _ _ hm, unitVec_getD hm', ihg _ hJ']
          _ = if a :: as = posDigits (n :: ns) J then 1 else 0 := by
              simp only [posDigits, List.cons.injEq]
              by_cases h1 : J % (n+1) = a
              · subst h1; by_cases h2 : as = posDigits ns (J / (n+1)) <;> simp [h2]
              · have h1' : a ≠ J % (n+1) := Ne.symm h1
                simp [h1, h1']

/-! ## `horner` -/

theorem horner_eq (Y : ℤ) : ∀ l : List ℤ, horner Y l = ∑ i ∈ range l.length, l.getD i 0 * Y ^ i
  | [] => by simp [horner]
  | a :: l => by
      rw [horner, horner_eq Y l, List.length_cons, sum_range_succ', mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      ring

theorem horner_counts (Y : ℤ) (c : List ℕ) :
    horner Y (c.map Int.ofNat) = ∑ t ∈ range c.length, ((c.getD t 0 : ℕ) : ℤ) * Y ^ t := by
  rw [horner_eq, List.length_map]
  refine sum_congr rfl fun t _ => ?_
  rw [getD_map_int]

end Bound27.Check
