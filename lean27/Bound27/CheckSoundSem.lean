import Bound27.CheckSoundVec

/-!
# Facts about the semantic definitions

Sums over lists, `colSum` (linearity, products, size), the norm
`|a| + 2|b|` on `ℤ√-3`, the size of `mval`, `dval`, `tval` and of their
products over the parts, and the interpolation identity behind `lsem`.
-/

namespace Bound27.Check
open Theory.HermitianCode Finset

/-! ## Sums -/

theorem sumZ_eq : ∀ l : List ℤ, sumZ l = l.sum
  | [] => rfl
  | a :: l => by rw [sumZ, sumZ_eq l, List.sum_cons]

theorem sumN_eq : ∀ l : List ℕ, sumN l = l.sum
  | [] => rfl
  | a :: l => by rw [sumN, sumN_eq l, List.sum_cons]

theorem prodN_eq : ∀ l : List ℕ, prodN l = l.prod
  | [] => rfl
  | a :: l => by rw [prodN, prodN_eq l, List.prod_cons]

theorem absSum_eq : ∀ l : List ℤ, (absSum l : ℤ) = (l.map fun a => |a|).sum
  | [] => rfl
  | a :: l => by
      rw [absSum, List.map_cons, List.sum_cons, ← absSum_eq l]
      push_cast
      rfl

theorem absSum_append : ∀ l l' : List ℤ, absSum (l ++ l') = absSum l + absSum l'
  | [], l' => by simp [absSum]
  | a :: l, l' => by rw [List.cons_append, absSum, absSum, absSum_append l l']; ring

theorem absSum_eq_range : ∀ l : List ℤ, (absSum l : ℤ) = ∑ i ∈ range l.length, |l.getD i 0|
  | [] => rfl
  | a :: l => by
      rw [absSum, List.length_cons, sum_range_succ']
      push_cast
      rw [absSum_eq_range l, add_comm]
      simp

theorem list_sum_finset_comm {β ι M : Type*} [AddCommMonoid M] (l : List β) (s : Finset ι)
    (g : β → ι → M) : (l.map fun x => ∑ i ∈ s, g x i).sum = ∑ i ∈ s, (l.map fun x => g x i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

theorem list_sum_comm {β γ M : Type*} [AddCommMonoid M] (l1 : List β) (l2 : List γ)
    (f : β → γ → M) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum =
      (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem abs_list_sum_le {β : Type*} (l : List β) (f : β → ℤ) :
    |(l.map f).sum| ≤ (l.map fun x => |f x|).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add_right ih _)

theorem list_sum_nonneg' {β : Type*} (l : List β) (f : β → ℤ) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- `∑ i < n, l_i g(s + i)`, summing `l` against `range' s n`. -/
theorem sum_zip_range' (g : ℕ → ℤ) : ∀ (l : List ℤ) (s : ℕ),
    ((l.zip (List.range' s l.length)).map fun y => y.1 * g y.2).sum =
      ∑ i ∈ range l.length, l.getD i 0 * g (s + i)
  | [], _ => by simp
  | a :: l, s => by
      rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons, List.sum_cons,
        sum_zip_range' g l (s+1), sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [show s + 1 * 1 + i = s + (i + 1) by ring]

theorem sum_zip_range (g : ℕ → ℤ) (l : List ℤ) (n : ℕ) (h : l.length = n) :
    ((l.zip (List.range n)).map fun y => y.1 * g y.2).sum = ∑ i ∈ range n, l.getD i 0 * g i := by
  subst h
  rw [List.range_eq_range', sum_zip_range' g l 0]
  simp

/-- `∑ x_i y_i` over two lists of the same length. -/
theorem sum_zip_mul : ∀ (a b : List ℤ), a.length = b.length →
    ((a.zip b).map fun y => y.1 * y.2).sum = ∑ i ∈ range a.length, a.getD i 0 * b.getD i 0
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_mul a b (by simpa using h),
        List.length_cons, sum_range_succ', add_comm]
      simp

/-! ## `colSum` -/

/-- One key per part. -/
def Supp (ps : List Part) (ws : List (List ℕ)) : Prop := List.Forall₂ (fun p w => w ∈ p.keys) ps ws

theorem mem_keys_of_mem_zip {p : Part} {x : List ℕ × List ℕ} (hx : x ∈ p.keys.zip p.counts) :
    x.1 ∈ p.keys := (List.of_mem_zip hx).1

theorem mem_counts_of_mem_zip {p : Part} {x : List ℕ × List ℕ} (hx : x ∈ p.keys.zip p.counts) :
    x.2 ∈ p.counts := (List.of_mem_zip hx).2

theorem colSum_congr : ∀ (ps : List Part) (ts : List ℕ) (f g : List (List ℕ) → ℤ),
    (∀ ws, Supp ps ws → f ws = g ws) → colSum f ps ts = colSum g ps ts
  | [], _, f, g, h => h [] List.Forall₂.nil
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, t :: ts, f, g, h => by
      simp only [colSum]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      rw [colSum_congr ps ts _ _ (fun ws hws => h _ (List.Forall₂.cons (mem_keys_of_mem_zip hx) hws))]

theorem colSum_sum {ι : Type*} (s : Finset ι) : ∀ (ps : List Part) (ts : List ℕ)
    (F : ι → List (List ℕ) → ℤ),
    colSum (fun ws => ∑ i ∈ s, F i ws) ps ts = ∑ i ∈ s, colSum (F i) ps ts
  | [], _, F => rfl
  | _ :: _, [], F => by simp [colSum]
  | p :: ps, t :: ts, F => by
      simp only [colSum]
      rw [← list_sum_finset_comm]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      rw [colSum_sum s ps ts (fun i ws => F i (x.1 :: ws)), mul_sum]

theorem colSum_mul (c : ℤ) : ∀ (ps : List Part) (ts : List ℕ) (f : List (List ℕ) → ℤ),
    colSum (fun ws => c * f ws) ps ts = c * colSum f ps ts
  | [], _, f => rfl
  | _ :: _, [], f => by simp [colSum]
  | p :: ps, t :: ts, f => by
      simp only [colSum]
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      rw [colSum_mul c ps ts (fun ws => f (x.1 :: ws))]
      ring

theorem colSum_zero (ps : List Part) (ts : List ℕ) : colSum (fun _ => 0) ps ts = 0 := by
  have := colSum_mul 0 ps ts (fun _ => 0)
  simpa using this

/-- `∏_p ∑_k cnt_k(t_p) [cond_p(u_k)] z^|u_k|`, the condition `head u = r` on part 0
when `first`. -/
def lsemF (r : ℕ) (z : ℤ) : Bool → List Part → List ℕ → ℤ
  | first, p :: ps, t :: ts =>
      keySum p t (fun u => if (!first || u.headD 0 == r) = true then z ^ sumN u else 0) *
        lsemF r z false ps ts
  | _, _, _ => 1

theorem keySum_int (p : Part) (t : ℕ) (g : List ℕ → ℤ) :
    keySum p t g = ((p.keys.zip p.counts).map fun x => ((x.2.getD t 0 : ℕ) : ℤ) * g x.1).sum := by
  simp [keySum]

theorem colSum_pow (r : ℕ) (z : ℤ) : ∀ (ps : List Part) (ts : List ℕ), ts.length = ps.length →
    ∀ (c : ℤ) (a : ℕ),
      colSum (fun ws => c * z ^ (a + sumN (ws.map sumN))) ps ts = c * z ^ a * lsemF r z false ps ts
  | [], [], _, c, a => by simp [colSum, lsemF, sumN]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | p :: ps, t :: ts, h, c, a => by
      simp only [colSum, lsemF, keySum_int]
      have hx : ∀ x : List ℕ × List ℕ,
          colSum (fun ws => c * z ^ (a + sumN ((x.1 :: ws).map sumN))) ps ts =
            c * z ^ (a + sumN x.1) * lsemF r z false ps ts := fun x => by
        have := colSum_pow r z ps ts (by simpa using h) c (a + sumN x.1)
        simpa only [List.map_cons, sumN, add_assoc] using this
      simp only [hx]
      rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      simp only [Bool.not_false, Bool.true_or, if_true, pow_add]
      ring

theorem colSum_ind (r : ℕ) (z : ℤ) (p : Part) (ps : List Part) (t : ℕ) (ts : List ℕ)
    (h : ts.length = ps.length) :
    colSum (fun ws => if (ws.headD []).headD 0 = r then z ^ sumN (ws.map sumN) else 0)
      (p :: ps) (t :: ts) = lsemF r z true (p :: ps) (t :: ts) := by
  simp only [colSum, lsemF, keySum_int, List.headD_cons, List.map_cons, sumN]
  have hx : ∀ x : List ℕ × List ℕ,
      colSum (fun ws => if x.1.headD 0 = r then z ^ (sumN x.1 + sumN (ws.map sumN)) else 0) ps ts =
        (if x.1.headD 0 = r then z ^ sumN x.1 else 0) * lsemF r z false ps ts := fun x => by
    split_ifs
    · have := colSum_pow r z ps ts h 1 (sumN x.1)
      simpa only [one_mul] using this
    · rw [colSum_zero, zero_mul]
  simp only [hx]
  rw [← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
  ring

theorem getD_le_sumN : ∀ (c : List ℕ) (t : ℕ), c.getD t 0 ≤ sumN c
  | [], _ => by simp
  | a :: c, 0 => by simp [sumN]
  | a :: c, t+1 => by
      simp only [List.getD_cons_succ, sumN]
      exact (getD_le_sumN c t).trans (Nat.le_add_left _ _)

theorem keyCnt_le (p : Part) (t : ℕ) :
    ((p.keys.zip p.counts).map fun x => ((x.2.getD t 0 : ℕ) : ℤ)).sum ≤ (total p : ℤ) := by
  have h1 : ∀ (keys counts : List (List ℕ)),
      ((keys.zip counts).map fun x => ((x.2.getD t 0 : ℕ) : ℤ)).sum ≤
        (counts.map fun c => ((sumN c : ℕ) : ℤ)).sum := by
    intro keys
    induction keys with
    | nil =>
        intro counts
        simp only [List.zip_nil_left, List.map_nil, List.sum_nil]
        exact list_sum_nonneg' _ _ (fun _ _ => by positivity)
    | cons k keys ih =>
        intro counts
        cases counts with
        | nil => simp
        | cons c counts =>
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
            exact add_le_add (by exact_mod_cast getD_le_sumN c t) (ih counts)
  refine (h1 p.keys p.counts).trans (le_of_eq ?_)
  unfold total
  rw [sumN_eq]
  push_cast
  simp only [List.map_map, Function.comp_def]

theorem colSum_abs : ∀ (ps : List Part) (ts : List ℕ) (f : List (List ℕ) → ℤ) (M : ℤ), 0 ≤ M →
    (∀ ws, Supp ps ws → |f ws| ≤ M) → |colSum f ps ts| ≤ (prodN (ps.map total) : ℤ) * M
  | [], _, f, M, _, h => by simpa [colSum, prodN] using h [] List.Forall₂.nil
  | _ :: _, [], _, M, hM, _ => by simp only [colSum, abs_zero]; positivity
  | p :: ps, t :: ts, f, M, hM, h => by
      simp only [colSum, List.map_cons, prodN]
      have hrest : ∀ x ∈ p.keys.zip p.counts,
          |colSum (fun ws => f (x.1 :: ws)) ps ts| ≤ (prodN (ps.map total) : ℤ) * M := fun x hx =>
        colSum_abs ps ts _ M hM (fun ws hws => h _ (List.Forall₂.cons (mem_keys_of_mem_zip hx) hws))
      refine (abs_list_sum_le _ _).trans ?_
      calc ((p.keys.zip p.counts).map fun x =>
              |((x.2.getD t 0 : ℕ) : ℤ) * colSum (fun ws => f (x.1 :: ws)) ps ts|).sum
          ≤ ((p.keys.zip p.counts).map fun x =>
              ((x.2.getD t 0 : ℕ) : ℤ) * ((prodN (ps.map total) : ℤ) * M)).sum := by
            refine List.sum_le_sum fun x hx => ?_
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left (hrest x hx) (by positivity)
        _ = ((p.keys.zip p.counts).map fun x => ((x.2.getD t 0 : ℕ) : ℤ)).sum *
              ((prodN (ps.map total) : ℤ) * M) := by rw [List.sum_map_mul_right]
        _ ≤ (total p : ℤ) * ((prodN (ps.map total) : ℤ) * M) :=
            mul_le_mul_of_nonneg_right (keyCnt_le p t) (by positivity)
        _ = _ := by push_cast; ring

end Bound27.Check
