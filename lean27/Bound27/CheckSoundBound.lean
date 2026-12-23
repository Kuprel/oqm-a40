import Bound27.CheckSoundSem

/-!
# Sizes of the row values and the target

The norm `ν(a + b√-3) = |a| + 2|b|` is submultiplicative. `mval`, `dval` and
`tval` are bounded by the counts of their part, hence so are their products
over the parts. The interpolation table gives `den * lsem` and its size.
-/

namespace Bound27.Check
open Theory.HermitianCode Finset

/-! ## Parts -/

theorem partOK_spec {p : Part} (h : partOK p = true) :
    0 < ntypes p ∧ p.counts.length = p.keys.length ∧ (∀ c ∈ p.counts, c.length = ntypes p) ∧
      ∀ u ∈ p.keys, Fits p.dims u := by
  simp only [partOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun u hu => fits_of_keyOK (h.2 u hu)⟩

theorem fits_sumN : ∀ {dims u : List ℕ}, Fits dims u → sumN u ≤ sumN dims
  | [], [], _ => le_refl _
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
      obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
      simp only [sumN]
      exact Nat.add_le_add h1 (fits_sumN h2)

theorem supp_weight : ∀ (ps : List Part) (ws : List (List ℕ)), (∀ p ∈ ps, partOK p = true) →
    Supp ps ws → sumN (ws.map sumN) ≤ sumN (ps.map fun p => sumN p.dims)
  | [], [], _, _ => le_refl _
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | p :: ps, w :: ws, hp, h => by
      obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
      simp only [List.map_cons, sumN]
      exact Nat.add_le_add (fits_sumN ((partOK_spec (hp p (by simp))).2.2.2 w h1))
        (supp_weight ps ws (fun q hq => hp q (by simp [hq])) h2)

theorem supp_root {p : Part} {ps : List Part} {ws : List (List ℕ)} (hp : partOK p = true)
    (hroot : p.dims.headD 0 = 1) (h : Supp (p :: ps) ws) : (ws.headD []).headD 0 ≤ 1 := by
  cases h with
  | cons h1 _ =>
    have hf := (partOK_spec hp).2.2.2 _ h1
    simp only [List.headD_cons]
    revert hroot hf
    rcases p.dims with _ | ⟨n, ns⟩
    · simp
    · intro hroot hf
      simp only [List.headD_cons] at hroot
      subst hroot
      cases hf with
      | cons ha _ => simpa using ha

/-! ## The norm on `ℤ√-3` -/

def nrm (z : ℤ√(-3)) : ℤ := |z.re| + 2 * |z.im|

theorem nrm_nonneg (z : ℤ√(-3)) : 0 ≤ nrm z := by unfold nrm; positivity

theorem abs_re_le_nrm (z : ℤ√(-3)) : |z.re| ≤ nrm z := by
  unfold nrm; have := abs_nonneg z.im; linarith

theorem nrm_add_le (z w : ℤ√(-3)) : nrm (z + w) ≤ nrm z + nrm w := by
  unfold nrm
  rw [Zsqrtd.re_add, Zsqrtd.im_add]
  have h1 := abs_add_le z.re w.re
  have h2 := abs_add_le z.im w.im
  linarith

theorem nrm_mul_le (z w : ℤ√(-3)) : nrm (z * w) ≤ nrm z * nrm w := by
  unfold nrm
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  have h1 : |z.re * w.re + -3 * z.im * w.im| ≤ |z.re| * |w.re| + 3 * (|z.im| * |w.im|) := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul]; norm_num; ring
  have h2 : |z.re * w.im + z.im * w.re| ≤ |z.re| * |w.im| + |z.im| * |w.re| := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul]
  have h3 : 0 ≤ |z.im| * |w.im| := by positivity
  nlinarith

theorem nrm_intCast_mul (n : ℤ) (z : ℤ√(-3)) : nrm ((n : ℤ√(-3)) * z) = |n| * nrm z := by
  unfold nrm
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  simp only [mul_zero, zero_mul, add_zero, abs_mul]
  ring

theorem nrm_intCast (n : ℤ) : nrm (n : ℤ√(-3)) = |n| := by
  unfold nrm; simp

theorem nrm_one : nrm 1 = 1 := by unfold nrm; simp

theorem nrm_θ : nrm θ = 2 := by unfold nrm θ; simp

theorem nrm_pow_le (z : ℤ√(-3)) : ∀ n : ℕ, nrm (z ^ n) ≤ nrm z ^ n
  | 0 => by simp [nrm_one]
  | n+1 => by
      rw [pow_succ, pow_succ]
      exact (nrm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (nrm_pow_le z n) (nrm_nonneg z))

theorem nrm_list_sum_le {β : Type*} (l : List β) (f : β → ℤ√(-3)) :
    nrm (l.map f).sum ≤ (l.map fun x => nrm (f x)).sum := by
  induction l with
  | nil => simp [nrm]
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (nrm_add_le _ _).trans (add_le_add_right ih _)

/-! ## Values of one part -/

theorem keySum_abs_le (p : Part) (t : ℕ) (g : List ℕ → ℤ) (M : ℤ) (hM : 0 ≤ M)
    (h : ∀ u ∈ p.keys, |g u| ≤ M) : |keySum p t g| ≤ (total p : ℤ) * M := by
  rw [keySum_int]
  refine (abs_list_sum_le _ _).trans ?_
  calc ((p.keys.zip p.counts).map fun x => |((x.2.getD t 0 : ℕ) : ℤ) * g x.1|).sum
      ≤ ((p.keys.zip p.counts).map fun x => ((x.2.getD t 0 : ℕ) : ℤ) * M).sum := by
        refine List.sum_le_sum fun x hx => ?_
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (h _ (mem_keys_of_mem_zip hx)) (by positivity)
    _ = ((p.keys.zip p.counts).map fun x => ((x.2.getD t 0 : ℕ) : ℤ)).sum * M := by
        rw [List.sum_map_mul_right]
    _ ≤ (total p : ℤ) * M := mul_le_mul_of_nonneg_right (keyCnt_le p t) hM

theorem keySum_nrm_le (p : Part) (t : ℕ) (g : List ℕ → ℤ√(-3)) (M : ℤ) (hM : 0 ≤ M)
    (h : ∀ u ∈ p.keys, nrm (g u) ≤ M) : nrm (keySum p t g) ≤ (total p : ℤ) * M := by
  unfold keySum
  refine (nrm_list_sum_le _ _).trans ?_
  calc ((p.keys.zip p.counts).map fun x =>
          nrm ((((x.2.getD t 0 : ℕ) : ℤ) : ℤ√(-3)) * g x.1)).sum
      ≤ ((p.keys.zip p.counts).map fun x => ((x.2.getD t 0 : ℕ) : ℤ) * M).sum := by
        refine List.sum_le_sum fun x hx => ?_
        rw [nrm_intCast_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (h _ (mem_keys_of_mem_zip hx)) (by positivity)
    _ = ((p.keys.zip p.counts).map fun x => ((x.2.getD t 0 : ℕ) : ℤ)).sum * M := by
        rw [List.sum_map_mul_right]
    _ ≤ (total p : ℤ) * M := mul_le_mul_of_nonneg_right (keyCnt_le p t) hM

theorem kprod_abs_le (K : ℕ → ℕ → ℕ → ℤ) (c : ℕ) (hK : ∀ n u j, u ≤ n → |K n u j| ≤ (c : ℤ) ^ n)
    (hc : 1 ≤ c) : ∀ (dims u js : List ℕ), Fits dims u → |kprod K dims u js| ≤ (c : ℤ) ^ sumN dims
  | [], _, _, _ => by simp [kprod, sumN]
  | _ :: _, [], _, h => by cases h
  | n :: ns, a :: as, [], h => by
      simp only [kprod, abs_one]
      exact one_le_pow₀ (by exact_mod_cast hc)
  | n :: ns, a :: as, j :: js, h => by
      obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
      simp only [kprod, sumN, abs_mul, pow_add]
      exact mul_le_mul (hK n a j h1) (kprod_abs_le K c hK hc ns as js h2) (abs_nonneg _)
        (by positivity)

theorem mval_abs_le {p : Part} (hp : partOK p = true) (j t : ℕ) :
    |mval p j t| ≤ (total p : ℤ) * 4 ^ sumN p.dims := by
  unfold mval
  refine keySum_abs_le p t _ _ (by positivity) fun u hu => ?_
  have := kprod_abs_le kraw4 4 (fun n u j h => by exact_mod_cast abs_kraw4_le h j) (by norm_num)
    p.dims u (posDigits p.dims j) ((partOK_spec hp).2.2.2 u hu)
  exact_mod_cast this

theorem dval_abs_le (p : Part) (j t : ℕ) : |dval p j t| ≤ (total p : ℤ) := by
  unfold dval
  have := keySum_abs_le p t (fun u => if u = posDigits p.dims j then 1 else 0) 1 (by norm_num)
    (fun u _ => by split_ifs <;> simp)
  simpa using this

theorem tval_nrm_le {p : Part} (hp : partOK p = true) (j t : ℕ) :
    nrm (tval p j t) ≤ (total p : ℤ) * 4 ^ sumN p.dims := by
  unfold tval
  refine keySum_nrm_le p t _ _ (by positivity) fun u hu => ?_
  have hk := kprod_abs_le kraw 2 (fun n u j h => by exact_mod_cast abs_kraw_le h j) (by norm_num)
    p.dims u (posDigits p.dims j) ((partOK_spec hp).2.2.2 u hu)
  rw [mul_comm, nrm_intCast_mul]
  have h1 : nrm (θ ^ (sumN p.dims - sumN u)) ≤ 2 ^ sumN p.dims := by
    refine (nrm_pow_le _ _).trans ?_
    rw [nrm_θ]
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  calc |kprod kraw p.dims u (posDigits p.dims j)| * nrm (θ ^ (sumN p.dims - sumN u))
      ≤ 2 ^ sumN p.dims * 2 ^ sumN p.dims :=
        mul_le_mul (by exact_mod_cast hk) h1 (nrm_nonneg _) (by positivity)
    _ = 4 ^ sumN p.dims := by rw [← mul_pow]; norm_num

/-! ## Products over the parts -/

theorem prodParts_le {α : Type*} [CommRing α] (nm : α → ℤ)
    (hmul : ∀ a b, nm (a * b) ≤ nm a * nm b) (hone : nm 1 ≤ 1) (hnn : ∀ a, 0 ≤ nm a)
    (f : Part → ℕ → ℕ → α) (bd : Part → ℕ) :
    ∀ (ps : List Part) (js ts : List ℕ), js.length = ps.length → ts.length = ps.length →
      (∀ p ∈ ps, ∀ j t, nm (f p j t) ≤ bd p) → nm (prodParts f ps js ts) ≤ (prodN (ps.map bd) : ℤ)
  | [], [], [], _, _, _ => by simpa [prodParts, prodN] using hone
  | [], _ :: _, _, h, _, _ => by simp at h
  | [], [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | p :: ps, j :: js, t :: ts, h1, h2, hb => by
      simp only [prodParts, List.map_cons, prodN]
      push_cast
      exact (hmul _ _).trans (mul_le_mul (hb p (by simp) j t)
        (prodParts_le nm hmul hone hnn f bd ps js ts (by simpa using h1) (by simpa using h2)
          (fun q hq => hb q (by simp [hq]))) (hnn _) (by positivity))

theorem prodN_map_mul {β : Type*} (f g : β → ℕ) :
    ∀ l : List β, prodN (l.map fun x => f x * g x) = prodN (l.map f) * prodN (l.map g)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, prodN, prodN_map_mul f g l]; ring

theorem prodN_map_pow {β : Type*} (c : ℕ) (g : β → ℕ) :
    ∀ l : List β, prodN (l.map fun x => c ^ g x) = c ^ sumN (l.map g)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, prodN, sumN, prodN_map_pow c g l, pow_add]

theorem prodParts_mval_le (ps : List Part) (hps : ∀ p ∈ ps, partOK p = true) (js ts : List ℕ)
    (h1 : js.length = ps.length) (h2 : ts.length = ps.length) :
    |prodParts mval ps js ts| ≤
      (prodN (ps.map total) : ℤ) * 4 ^ sumN (ps.map fun p => sumN p.dims) := by
  have := prodParts_le (fun a : ℤ => |a|) (fun a b => le_of_eq (abs_mul a b)) (by simp)
    (fun a => abs_nonneg a) mval (fun p => total p * 4 ^ sumN p.dims) ps js ts h1 h2
    (fun p hp j t => by push_cast; exact mval_abs_le (hps p hp) j t)
  rw [prodN_map_mul, prodN_map_pow] at this
  push_cast at this
  exact this

theorem prodParts_dval_le (ps : List Part) (js ts : List ℕ)
    (h1 : js.length = ps.length) (h2 : ts.length = ps.length) :
    |prodParts dval ps js ts| ≤ (prodN (ps.map total) : ℤ) :=
  prodParts_le (fun a : ℤ => |a|) (fun a b => le_of_eq (abs_mul a b)) (by simp)
    (fun a => abs_nonneg a) dval total ps js ts h1 h2 (fun p _ j t => dval_abs_le p j t)

theorem prodParts_tval_le (ps : List Part) (hps : ∀ p ∈ ps, partOK p = true) (js ts : List ℕ)
    (h1 : js.length = ps.length) (h2 : ts.length = ps.length) :
    nrm (prodParts tval ps js ts) ≤ (prodN (ps.map fun p => 3 * total p * 6 ^ sumN p.dims) : ℤ) :=
  prodParts_le nrm nrm_mul_le (le_of_eq nrm_one) nrm_nonneg tval _ ps js ts h1 h2
    (fun p hp j t => by
      refine (tval_nrm_le (hps p hp) j t).trans ?_
      push_cast
      have h4 : (4 : ℤ) ^ sumN p.dims ≤ 6 ^ sumN p.dims :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h0 : (0 : ℤ) ≤ total p := by positivity
      have h6 : (0 : ℤ) ≤ 6 ^ sumN p.dims := by positivity
      nlinarith)

/-! ## The interpolation table -/

theorem ellC_eq_ell (N : ℕ) (s : Bool) (k r d : ℕ) : ellC N s k r d = ell N s k r d := by
  simp only [ellC, ell, ← Nat.choose_eq_descFactorial_div_factorial]

theorem ell_odd (N : ℕ) (s : Bool) (k r d : ℕ) (h : d % 2 = 1) : ell N s k r d = 0 := by
  simp [ell, h]

theorem lookupI_mem : ∀ (it : ITab) {s : Bool} {k den : ℕ} {al : List (List ℤ)},
    lookupI s k it = (den, al) → 0 < den → (s, k, den, al) ∈ it
  | [], _, _, _, _, h, hd => by
      simp only [lookupI, Prod.mk.injEq] at h
      omega
  | (s', k', den', al') :: t, s, k, den, al, h, hd => by
      unfold lookupI at h
      split_ifs at h with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨rfl, rfl⟩ := h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (lookupI_mem t h hd)

/-- What `itabOK` says about one entry. -/
structure ISpec (N : ℕ) (s : Bool) (k den : ℕ) (al : List (List ℤ)) : Prop where
  len : al.length = 2
  rows : ∀ row ∈ al, row.length = N + 1
  interp : ∀ r < 2, ∀ d ≤ N,
    ∑ e ∈ range (N+1), (al.getD r []).getD e 0 * ((e : ℤ) - ((N/2 : ℕ) : ℤ)) ^ d =
      den * ell N s k r d

theorem ispec_of_itabOK {N : ℕ} {it : ITab} (h : itabOK N it = true) {s : Bool} {k den : ℕ}
    {al : List (List ℤ)} (hm : (s, k, den, al) ∈ it) : ISpec N s k den al := by
  unfold itabOK at h
  have h1 := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h1
  obtain ⟨⟨hlen, hrows⟩, hint⟩ := h1
  refine ⟨hlen, hrows, fun r hr d hd => ?_⟩
  have hrow : (al.getD r []).length = N + 1 := by
    apply hrows
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  have := hint r hr d (by omega)
  rw [sumZ_eq, sum_zip_range (fun e => ((e : ℤ) - ((N/2 : ℕ) : ℤ)) ^ d) _ _ hrow,
    ellC_eq_ell] at this
  exact this

theorem ispec_top {N : ℕ} {s : Bool} {k den : ℕ} {al : List (List ℤ)} (hs : ISpec N s k den al)
    (r : ℕ) (hr : r < 2) (hN : N % 2 = 1) : (al.getD r []).getD N 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = 2 * m + 1 := ⟨N / 2, by omega⟩
  have hm : (2 * m + 1) / 2 = m := by omega
  apply top_weight_zero m (fun e => (al.getD r []).getD e 0)
    (fun d => (den : ℤ) * ell (2*m+1) s k r d)
  · intro d hd
    have := hs.interp r hr d hd
    rw [hm] at this
    exact this
  · intro d hd
    rw [ell_odd _ _ _ _ _ hd, mul_zero]

theorem ispec_bound {N : ℕ} {s : Bool} {k den : ℕ} {al : List (List ℤ)} (hs : ISpec N s k den al)
    (hN : 2 ≤ N) (r : ℕ) (hr : r < 2) (d : ℕ) (hd : d ≤ N) :
    |(den : ℤ) * ell N s k r d| ≤ (absSum al.flatten : ℤ) * ((N/2 : ℕ) : ℤ) ^ N := by
  rw [← hs.interp r hr d hd]
  refine (interp_bound N d hN hd _ (fun h => ispec_top hs r hr h)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨a0, a1, hal⟩ := List.length_eq_two.1 hs.len
  have hl0 : a0.length = N + 1 := hs.rows a0 (by simp [hal])
  have hl1 : a1.length = N + 1 := hs.rows a1 (by simp [hal])
  have e0 := absSum_eq_range a0
  have e1 := absSum_eq_range a1
  rw [hl0] at e0
  rw [hl1] at e1
  have hflat : al.flatten = a0 ++ a1 := by simp [hal]
  rw [hflat, absSum_append]
  push_cast
  have n0 : (0 : ℤ) ≤ absSum a0 := by positivity
  have n1 : (0 : ℤ) ≤ absSum a1 := by positivity
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · simp only [hal, List.getD_cons_zero]; rw [← e0]; linarith
  · simp only [hal, List.getD_cons_succ, List.getD_cons_zero]; rw [← e1]; linarith

/-! ## The target -/

theorem digits_length : ∀ (ps : List Part) (col : ℕ), (digits ps col).length = ps.length
  | [], _ => rfl
  | p :: ps, col => by simp [digits, digits_length ps]

/-- The facts of `sysOK` used for the target. -/
structure SysFacts (s : Sys) : Prop where
  parts : ∀ p ∈ s.parts, partOK p = true
  weight : sumN (s.parts.map fun p => sumN p.dims) = s.N
  root : (s.parts.headD ⟨[], [], []⟩).dims.headD 0 = 1
  ne : s.parts ≠ []
  N2 : 2 ≤ s.N

theorem supp_facts {s : Sys} (hs : SysFacts s) {ws : List (List ℕ)} (h : Supp s.parts ws) :
    (ws.headD []).headD 0 < 2 ∧ sumN (ws.map sumN) ≤ s.N := by
  refine ⟨?_, hs.weight ▸ supp_weight _ _ hs.parts h⟩
  obtain ⟨p0, ps, hps⟩ := List.exists_cons_of_ne_nil hs.ne
  have hroot := hs.root
  rw [hps] at h hroot
  have := supp_root (hs.parts p0 (by simp [hps])) hroot h
  omega

theorem lsem_interp {s : Sys} (hs : SysFacts s) {sign : Bool} {k den : ℕ} {al : List (List ℤ)}
    (hi : ISpec s.N sign k den al) (col : ℕ) :
    (den : ℤ) * lsem s sign k col = ∑ r ∈ range 2, ∑ i ∈ range (s.N+1),
      (al.getD r []).getD i 0 *
        lsemF r ((i : ℤ) - ((s.N/2 : ℕ) : ℤ)) true s.parts (digits s.parts col) := by
  unfold lsem
  rw [← colSum_mul]
  rw [colSum_congr _ _ _ (fun ws => ∑ r ∈ range 2, ∑ i ∈ range (s.N+1),
      (al.getD r []).getD i 0 * (if (ws.headD []).headD 0 = r then
        ((i : ℤ) - ((s.N/2 : ℕ) : ℤ)) ^ sumN (ws.map sumN) else 0))]
  · rw [colSum_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [colSum_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [colSum_mul]
    congr 1
    obtain ⟨p0, ps, hps⟩ := List.exists_cons_of_ne_nil hs.ne
    rw [hps]
    exact colSum_ind _ _ _ _ _ _ (digits_length ps _)
  · intro ws hws
    obtain ⟨hr, hd⟩ := supp_facts hs hws
    rw [sum_eq_single_of_mem ((ws.headD []).headD 0) (mem_range.2 hr)]
    · simp only
      exact (hi.interp _ hr _ hd).symm
    · intro r _ hne
      refine sum_eq_zero fun i _ => ?_
      rw [if_neg (Ne.symm hne), mul_zero]

theorem lsem_bound {s : Sys} (hs : SysFacts s) {sign : Bool} {k den : ℕ} {al : List (List ℤ)}
    (hi : ISpec s.N sign k den al) (col : ℕ) :
    |(den : ℤ) * lsem s sign k col| ≤
      (absSum al.flatten : ℤ) * (prodN (s.parts.map total) : ℤ) * ((s.N/2 : ℕ) : ℤ) ^ s.N := by
  unfold lsem
  rw [← colSum_mul]
  refine (colSum_abs _ _ _ ((absSum al.flatten : ℤ) * ((s.N/2 : ℕ) : ℤ) ^ s.N) (by positivity)
    fun ws hws => ?_).trans (le_of_eq (by ring))
  obtain ⟨hr, hd⟩ := supp_facts hs hws
  exact ispec_bound hi hs.N2 _ hr _ hd

end Bound27.Check
