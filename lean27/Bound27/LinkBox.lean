import Bound27.CheckSem
import Bound27.Positivity

/-!
# Bookkeeping for `Link.lean`

* `box ns`: the lists `l` with `l_i ≤ ns_i`, as a `Finset`, and sums over it.
* `colSumR`: the sum over one key per part of `Check.colSum`, with values in
  any commutative ring.
* `prodG`, `kprodR`, `flatPos`: products over parts and over groups, and the
  concatenated positions.
* Facts about groups and profiles of a code: the group sizes add up to the
  length, the profile entries add up to the weight.
-/

namespace Bound27
open Theory.HermitianCode Check Finset

/-! ## Boxes -/

/-- `(a, l) ↦ a :: l`. -/
def consEmb : ℕ × List ℕ ↪ List ℕ :=
  ⟨fun x => x.1 :: x.2, fun _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

theorem consEmb_apply (x : ℕ × List ℕ) : consEmb x = x.1 :: x.2 := rfl

/-- The lists `l` of the length of `ns` with `l_i ≤ ns_i`. -/
def box : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | n :: ns => ((range (n+1)) ×ˢ box ns).map consEmb

theorem mem_box {ns l : List ℕ} : l ∈ box ns ↔ List.Forall₂ (· ≤ ·) l ns := by
  induction ns generalizing l with
  | nil => simp [box]
  | cons n ns ih =>
    cases l with
    | nil => simp [box, consEmb_apply]
    | cons a l => simp [box, ih, consEmb_apply]

theorem length_of_mem_box {ns l : List ℕ} (h : l ∈ box ns) : l.length = ns.length :=
  (mem_box.mp h).length_eq

theorem sum_box_cons {M : Type*} [AddCommMonoid M] (n : ℕ) (ns : List ℕ) (f : List ℕ → M) :
    ∑ l ∈ box (n :: ns), f l = ∑ a ∈ range (n+1), ∑ l ∈ box ns, f (a :: l) := by
  rw [box, sum_map, sum_product]
  rfl

theorem sum_box_append {M : Type*} [AddCommMonoid M] (as bs : List ℕ) (f : List ℕ → M) :
    ∑ l ∈ box (as ++ bs), f l = ∑ u ∈ box as, ∑ v ∈ box bs, f (u ++ v) := by
  induction as generalizing f with
  | nil => simp [box]
  | cons a as ih => simp only [List.cons_append, sum_box_cons, ih]

/-! ## List sums -/

theorem list_sum_finset_sum {β κ M : Type*} [AddCommMonoid M] (L : List β) (s : Finset κ)
    (f : β → κ → M) :
    (L.map fun x => ∑ i ∈ s, f x i).sum = ∑ i ∈ s, (L.map fun x => f x i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, sum_add_distrib]

theorem list_sum_map_sub {β M : Type*} [AddCommGroup M] (L : List β) (f h : β → M) :
    (L.map fun x => f x - h x).sum = (L.map f).sum - (L.map h).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem cast_list_sum_map {β α : Type*} [CommRing α] (L : List β) (φ : β → ℤ) :
    (((L.map φ).sum : ℤ) : α) = (L.map fun x => ((φ x : ℤ) : α)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem natCast_list_sum_map {β α : Type*} [CommRing α] (L : List β) (φ : β → ℕ) :
    ((((L.map φ).sum : ℕ) : ℤ) : α) = (L.map fun x => (((φ x : ℕ) : ℤ) : α)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Int.cast_add, ih]

theorem sumN_eq_sum (l : List ℕ) : sumN l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumN, ih]

theorem sumN_map_sumN (ws : List (List ℕ)) : sumN (ws.map sumN) = sumN ws.flatten := by
  simp only [sumN_eq_sum, List.sum_flatten]
  congr 1
  apply List.map_congr_left
  intro w _
  simp [sumN_eq_sum]

/-! ## Keys -/

theorem partOK_key {p : Part} (h : partOK p = true) {u : List ℕ} (hu : u ∈ p.keys) :
    List.Forall₂ (· ≤ ·) u p.dims := by
  simp only [partOK, keyOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨hl, hz⟩ := h.2 u hu
  exact List.forall₂_iff_zip.mpr ⟨hl, fun hab => hz _ hab⟩

theorem length_digits : ∀ (ps : List Part) (c : ℕ), (digits ps c).length = ps.length
  | [], _ => rfl
  | p :: ps, c => by simp [digits, length_digits ps]

theorem length_posDigits : ∀ (ns : List ℕ) (j : ℕ), (posDigits ns j).length = ns.length
  | [], _ => rfl
  | n :: ns, j => by simp [posDigits, length_posDigits ns]

/-! ## Sums over one key per part -/

/-- `Check.colSum` with values in a commutative ring. -/
def colSumR {α : Type*} [CommRing α] (f : List (List ℕ) → α) : List Part → List ℕ → α
  | [], _ => f []
  | p :: ps, t :: ts =>
      ((p.keys.zip p.counts).map fun x =>
        (((x.2.getD t 0 : ℕ) : ℤ) : α) * colSumR (fun ws => f (x.1 :: ws)) ps ts).sum
  | _ :: _, [] => 0

theorem colSum_eq_colSumR (ps : List Part) (f : List (List ℕ) → ℤ) (ts : List ℕ) :
    colSum f ps ts = colSumR f ps ts := by
  induction ps generalizing f ts with
  | nil => rfl
  | cons p ps ih =>
    cases ts with
    | nil => rfl
    | cons t ts => simp only [colSum, colSumR, ih, Int.cast_id]

theorem colSumR_mul_left {α : Type*} [CommRing α] (a : α) (ps : List Part)
    (f : List (List ℕ) → α) (ts : List ℕ) :
    colSumR (fun ws => a * f ws) ps ts = a * colSumR f ps ts := by
  induction ps generalizing f ts with
  | nil => rfl
  | cons p ps ih =>
    cases ts with
    | nil => simp [colSumR]
    | cons t ts =>
      simp only [colSumR, ih, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro x _
      ring

/-- `∏_p G p j_p w_p`. -/
def prodG {α : Type*} [CommRing α] (G : Part → ℕ → List ℕ → α) :
    List Part → List ℕ → List (List ℕ) → α
  | p :: ps, j :: js, w :: ws => G p j w * prodG G ps js ws
  | _, _, _ => 1

theorem prodParts_keySum {α : Type*} [CommRing α] (G : Part → ℕ → List ℕ → α) (ps : List Part)
    (js ts : List ℕ) (hj : js.length = ps.length) (ht : ts.length = ps.length) :
    prodParts (fun p j t => keySum p t (G p j)) ps js ts = colSumR (prodG G ps js) ps ts := by
  induction ps generalizing js ts with
  | nil => cases js <;> cases ts <;> rfl
  | cons p ps ih =>
    cases js with
    | nil => simp at hj
    | cons j js =>
      cases ts with
      | nil => simp at ht
      | cons t ts =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hj ht
        simp only [prodParts, colSumR, prodG, colSumR_mul_left]
        rw [ih js ts hj ht, keySum, ← List.sum_map_mul_right]
        congr 1
        apply List.map_congr_left
        intro x _
        ring

/-! ## Products over groups -/

/-- `kprod` with values in a commutative ring. -/
def kprodR {α : Type*} [CommRing α] (K : ℕ → ℕ → ℕ → α) : List ℕ → List ℕ → List ℕ → α
  | n :: ns, u :: us, j :: js => K n u j * kprodR K ns us js
  | _, _, _ => 1

theorem kprodR_nil {α : Type*} [CommRing α] (K : ℕ → ℕ → ℕ → α) (us js : List ℕ) :
    kprodR K [] us js = 1 := by
  cases us <;> cases js <;> rfl

theorem kprod_eq_kprodR (K : ℕ → ℕ → ℕ → ℤ) :
    ∀ ns us js : List ℕ, kprod K ns us js = kprodR K ns us js
  | [], us, js => by cases us <;> cases js <;> rfl
  | _ :: _, [], js => by cases js <;> rfl
  | _ :: _, _ :: _, [] => rfl
  | n :: ns, u :: us, j :: js => by simp only [kprod, kprodR, kprod_eq_kprodR K ns us js]

theorem kprodR_append {α : Type*} [CommRing α] (K : ℕ → ℕ → ℕ → α) (b v d : List ℕ) :
    ∀ (a u c : List ℕ), u.length = a.length → c.length = a.length →
      kprodR K (a ++ b) (u ++ v) (c ++ d) = kprodR K a u c * kprodR K b v d
  | [], [], [], _, _ => by simp [kprodR_nil]
  | [], _ :: _, _, hu, _ => by simp at hu
  | [], [], _ :: _, _, hc => by simp at hc
  | _ :: _, [], _, hu, _ => by simp at hu
  | _ :: _, _ :: _, [], _, hc => by simp at hc
  | n :: a, x :: u, z :: c, hu, hc => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hc
      simp only [List.cons_append, kprodR]
      rw [kprodR_append K b v d a u c hu hc, mul_assoc]

theorem kprodR_ofFn {α : Type*} [CommRing α] (K : ℕ → ℕ → ℕ → α) :
    ∀ (ns J : List ℕ) {b : ℕ} (w : Fin b → ℕ), ns.length = b → J.length = b →
      kprodR K ns (List.ofFn w) J = ∏ i : Fin b, K (ns.getD i 0) (w i) (J.getD i 0)
  | [], J, b, w, hn, _ => by
      obtain rfl : b = 0 := by simpa using hn.symm
      simp [kprodR_nil]
  | _ :: _, [], b, w, hn, hJ => by simp at hn hJ; omega
  | n :: ns, j :: J, b, w, hn, hJ => by
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨ns.length, by simp at hn; omega⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hn hJ
      rw [List.ofFn_succ, kprodR, kprodR_ofFn K ns J (fun i => w i.succ) hn hJ,
        Fin.prod_univ_succ]
      simp

/-- The positions of the parts, digit by digit, concatenated. -/
def flatPos : List Part → List ℕ → List ℕ
  | p :: ps, j :: js => posDigits p.dims j ++ flatPos ps js
  | _, _ => []

theorem length_flatPos : ∀ (ps : List Part) (js : List ℕ), js.length = ps.length →
    (flatPos ps js).length = ((ps.map Part.dims).flatten).length
  | [], js, _ => by cases js <;> rfl
  | _ :: _, [], h => by simp at h
  | p :: ps, j :: js, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [flatPos, length_posDigits, length_flatPos ps js h]

theorem prodG_kprodR {α : Type*} [CommRing α] (K : ℕ → ℕ → ℕ → α)
    (G : Part → ℕ → List ℕ → α) (ps : List Part) (hok : ∀ p ∈ ps, partOK p = true)
    (hG : ∀ p ∈ ps, ∀ j, ∀ u ∈ p.keys, G p j u = kprodR K p.dims u (posDigits p.dims j))
    (js : List ℕ) (hj : js.length = ps.length) (ws : List (List ℕ))
    (hw : List.Forall₂ (fun w p => w ∈ p.keys) ws ps) :
    prodG G ps js ws = kprodR K (ps.map Part.dims).flatten ws.flatten (flatPos ps js) := by
  induction ps generalizing js ws with
  | nil =>
    obtain rfl := List.forall₂_nil_right_iff.mp hw
    cases js <;> simp [prodG, kprodR_nil]
  | cons p ps ih =>
    cases js with
    | nil => simp at hj
    | cons j js =>
      match ws, hw with
      | w :: ws, .cons hw0 hws =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hj
        have hpk : partOK p = true := hok p (by simp)
        have hl : w.length = p.dims.length := (partOK_key hpk hw0).length_eq
        simp only [prodG, flatPos, List.map_cons, List.flatten_cons]
        rw [kprodR_append K _ _ _ _ _ _ hl (length_posDigits _ _), hG p (by simp) j w hw0,
          ih (fun q hq => hok q (by simp [hq])) (fun q hq => hG q (by simp [hq])) js hj ws hws]

/-- The product of indicators is the indicator of equality. -/
theorem kprodR_ite {α : Type*} [CommRing α] :
    ∀ (ns us js : List ℕ), us.length = ns.length → js.length = ns.length →
      kprodR (fun _ u j => if u = j then (1:α) else 0) ns us js = if us = js then 1 else 0
  | [], [], [], _, _ => by simp [kprodR_nil]
  | [], _ :: _, _, hu, _ => by simp at hu
  | [], [], _ :: _, _, hc => by simp at hc
  | _ :: _, [], _, hu, _ => by simp at hu
  | _ :: _, _ :: _, [], _, hc => by simp at hc
  | n :: ns, u :: us, j :: js, hu, hj => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hj
      simp only [kprodR, kprodR_ite ns us js hu hj, List.cons.injEq]
      by_cases h1 : u = j <;> by_cases h2 : us = js <;> simp [h1, h2]

theorem sumN_le {us ns : List ℕ} (h : List.Forall₂ (· ≤ ·) us ns) : sumN us ≤ sumN ns := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih => simp only [sumN]; omega

theorem headD_ofFn {b : ℕ} (f : Fin b → ℕ) (hb : 0 < b) : (List.ofFn f).headD 0 = f ⟨0, hb⟩ := by
  cases b with
  | zero => omega
  | succ b => rw [List.ofFn_succ]; rfl

/-! ## `√-3` -/

theorem re_list_sum_map {β : Type*} (L : List β) (f : β → ℤ) (P : β → ℤ√(-3)) :
    (L.map fun c => ((f c : ℤ) : ℤ√(-3)) * P c).sum.re = (L.map fun c => f c * (P c).re).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- The `√-3` factors of a product over groups add up. -/
theorem kprodR_theta {ns us : List ℕ} (h : List.Forall₂ (· ≤ ·) us ns) :
    ∀ js : List ℕ, js.length = ns.length →
      kprodR (fun n u j => θ ^ (n - u) * ((kraw n u j : ℤ) : ℤ√(-3))) ns us js
        = θ ^ (sumN ns - sumN us) * ((kprod kraw ns us js : ℤ) : ℤ√(-3)) := by
  induction h with
  | nil =>
    intro js hjs
    cases js with
    | nil => rw [kprod_eq_kprodR, kprodR_nil, kprodR_nil]; simp [sumN]
    | cons _ _ => simp at hjs
  | @cons a n us ns hab hrest ih =>
    intro js hjs
    cases js with
    | nil => simp at hjs
    | cons j js =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hjs
      have hle := sumN_le hrest
      simp only [kprodR, kprod, sumN]
      rw [ih js hjs, show n + sumN ns - (a + sumN us) = (n - a) + (sumN ns - sumN us) by omega,
        pow_add]
      push_cast
      ring

theorem θ_sq : θ ^ 2 = -3 := by
  ext <;> simp [θ, pow_two]

theorem sgnN_eq (N : ℕ) : sgnN N = (-1) ^ (N / 2) := by
  unfold sgnN
  split_ifs with h
  · exact ((Nat.even_iff.mpr h).neg_one_pow).symm
  · exact ((Nat.odd_iff.mpr (by omega)).neg_one_pow).symm

theorem sign_identity (N w : ℕ) (hN : 2 * (N / 2) = N) (hw : 2 * (w / 2) = w) (hle : w ≤ N) :
    (3:ℤ) ^ (N / 2) * (sgnN N * (-3) ^ ((N - w) / 2)) = (-1) ^ (w / 2) * 3 ^ (N - w / 2) := by
  rw [sgnN_eq]
  obtain ⟨c, d, rfl, rfl⟩ : ∃ c d, w = 2 * c ∧ N = 2 * (c + d) :=
    ⟨w / 2, N / 2 - w / 2, hw.symm, by omega⟩
  rw [show 2 * (c + d) / 2 = c + d by omega, show 2 * c / 2 = c by omega,
    show (2 * (c + d) - 2 * c) / 2 = d by omega, show 2 * (c + d) - c = c + 2 * d by omega,
    neg_pow (3:ℤ) d]
  have h1 : ((-1:ℤ) ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination ((-1:ℤ) ^ c * 3 ^ (c + 2 * d)) * h1

/-! ## Groups and profiles -/

section Groups
variable {ι : Type*} [Fintype ι] {b : ℕ}

theorem sum_group_card (g : ι → Fin b) : ∑ i, (group g i).card = Fintype.card ι := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := g) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  rfl

theorem profile_le_card (g : ι → Fin b) (x : ι → Letter) (i : Fin b) :
    profile g x i ≤ (group g i).card :=
  card_filter_le _ _

theorem sum_profile (g : ι → Fin b) (x : ι → Letter) : ∑ i, profile g x i = weight x := by
  unfold weight
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (s := univ.filter fun i => x i ≠ 0)
    (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun i _ => ?_
  unfold profile wtOn group
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

theorem profile_root (g : ι → Fin b) (x : ι → Letter) {root : ι} (i : Fin b)
    (hr : g root = i) (hc : (group g i).card = 1) :
    profile g x i = if x root = 0 then 0 else 1 := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hc
  have hroot : root ∈ group g i := by simp [group, hr]
  rw [ha, mem_singleton] at hroot
  subst hroot
  unfold profile wtOn
  rw [ha, filter_singleton]
  split_ifs <;> simp_all

end Groups

end Bound27
