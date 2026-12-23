import Bound27.CheckSoundBound
import Bound27.CheckSoundTree

/-!
# The packed tables

Each entry of the tables of a part is a polynomial in `Y = X^S` whose
coefficient at a type `t` is the semantic value at `t`. The products of
entries over the parts are then the packed vectors over all columns.
-/

namespace Bound27.Check
open Theory.HermitianCode Finset

/-! ## `combine` and `combine2` -/

theorem getD_zip {α β : Type*} (a : α) (b : β) : ∀ (v : List α) (w : List β) (j : ℕ),
    j < v.length → j < w.length → (v.zip w).getD j (a, b) = (v.getD j a, w.getD j b)
  | [], _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: v, _ :: w, j+1, h1, h2 => by
      simp only [List.zip_cons_cons, List.getD_cons_succ]
      exact getD_zip a b v w j (by simpa using h1) (by simpa using h2)

theorem combine_spec (np : ℕ) : ∀ l : List (List ℤ × ℤ), (∀ e ∈ l, e.1.length = np) →
    (combine np l).length = np ∧
      ∀ j < np, (combine np l).getD j 0 = (l.map fun e => e.1.getD j 0 * e.2).sum
  | [], _ => ⟨by simp [combine], fun j hj => by
      simp [combine, List.getD_eq_getElem?_getD, hj]⟩
  | (v, x) :: t, h => by
      obtain ⟨ihl, ihg⟩ := combine_spec np t (fun e he => h e (by simp [he]))
      have hv : v.length = np := h (v, x) (by simp)
      refine ⟨by simp [combine, ihl, hv], fun j hj => ?_⟩
      simp only [combine]
      rw [getD_zipWith _ 0 0 0 v _ j (by omega) (by omega), ihg j hj]
      simp

theorem combine2_spec (np : ℕ) : ∀ l : List (List ℤ × List ℤ × ℤ × ℤ),
    (∀ e ∈ l, e.1.length = np ∧ e.2.1.length = np) →
    (combine2 np l).length = np ∧
      ∀ j < np, (combine2 np l).getD j (0, 0) =
        ((l.map fun e => e.1.getD j 0 * e.2.2.1).sum, (l.map fun e => e.2.1.getD j 0 * e.2.2.2).sum)
  | [], _ => ⟨by simp [combine2], fun j hj => by
      simp [combine2, List.getD_eq_getElem?_getD, hj]⟩
  | (v, w, x, y) :: t, h => by
      obtain ⟨ihl, ihg⟩ := combine2_spec np t (fun e he => h e (by simp [he]))
      have hv : v.length = np := (h (v, w, x, y) (by simp)).1
      have hw : w.length = np := (h (v, w, x, y) (by simp)).2
      refine ⟨by simp [combine2, ihl, hv, hw], fun j hj => ?_⟩
      simp only [combine2]
      rw [getD_zipWith _ (0, 0) (0, 0) (0, 0) (v.zip w) _ j (by simp; omega) (by omega),
        getD_zip 0 0 v w j (by omega) (by omega), ihg j hj]
      simp

/-! ## One part -/

theorem mem_keys_of_mem_zip' {keys : List (List ℕ)} {l : List ℤ} {x : List ℕ × ℤ}
    (hx : x ∈ keys.zip l) : x.1 ∈ keys := (List.of_mem_zip hx).1

theorem kp_sum {β : Type*} [CommRing β] (p : Part) (hp : partOK p = true) (Y : ℤ)
    (g : List ℕ → β) :
    ((p.keys.zip (p.counts.map fun c => horner Y (c.map Int.ofNat))).map fun x =>
        g x.1 * ((x.2 : ℤ) : β)).sum = ∑ t ∈ range (ntypes p), keySum p t g * (Y : β) ^ t := by
  rw [List.zip_map_right, List.map_map]
  unfold keySum
  simp_rw [← List.sum_map_mul_right]
  rw [← list_sum_finset_comm]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  rw [horner_counts, (partOK_spec hp).2.2.1 x.2 (mem_counts_of_mem_zip hx)]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  ring

theorem kp_sum_int (p : Part) (hp : partOK p = true) (Y : ℤ) (g : List ℕ → ℤ) :
    ((p.keys.zip (p.counts.map fun c => horner Y (c.map Int.ofNat))).map fun x =>
        g x.1 * x.2).sum = ∑ t ∈ range (ntypes p), keySum p t g * Y ^ t := by
  simpa using kp_sum p hp Y g

theorem fits_length {dims u : List ℕ} (h : Fits dims u) : u.length = dims.length :=
  List.Forall₂.length_eq h

theorem mt_entry (B : ℕ) (first : Bool) (S : ℕ) (p : Part) (hp : partOK p = true) :
    (prePart B first S p).mt.length = numPos p.dims ∧ ∀ j < numPos p.dims,
      (prePart B first S p).mt.getD j (0, 0) =
        (∑ t ∈ range (ntypes p), mval p j t * (p2 (B*S)) ^ t,
         ∑ t ∈ range (ntypes p), dval p j t * (p2 (B*S)) ^ t) := by
  have hfit := (partOK_spec hp).2.2.2
  simp only [prePart]
  obtain ⟨hl, hg⟩ := combine2_spec (numPos p.dims)
    ((p.keys.zip (p.counts.map fun c => horner (p2 (B*S)) (c.map Int.ofNat))).map fun x =>
      (kvec 3 p.dims x.1, ivec p.dims x.1, x.2, x.2)) (by
        intro e he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        have hf := hfit _ (mem_keys_of_mem_zip' hx)
        exact ⟨(kvec3_spec _ _ hf).1, (ivec_spec _ _ (fits_length hf)).1⟩)
  refine ⟨hl, fun j hj => ?_⟩
  rw [hg j hj, List.map_map, List.map_map]
  simp only [mval, dval]
  congr 1
  · rw [← kp_sum_int p hp]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    simp only [Function.comp_apply]
    rw [(kvec3_spec _ _ (hfit _ (mem_keys_of_mem_zip' hx))).2 j hj]
  · rw [← kp_sum_int p hp]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    simp only [Function.comp_apply]
    rw [(ivec_spec _ _ (fits_length (hfit _ (mem_keys_of_mem_zip' hx)))).2 j hj]

theorem θ_pow (e : ℕ) : θ ^ e = if e % 2 = 0 then (((-3 : ℤ) ^ (e/2) : ℤ) : ℤ√(-3))
    else (((-3 : ℤ) ^ (e/2) : ℤ) : ℤ√(-3)) * θ := by
  have h2 : θ ^ 2 = -3 := by decide
  conv_lhs => rw [← Nat.div_add_mod e 2, pow_add, pow_mul, h2]
  rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]

theorem toZ_sum {β : Type*} (l : List β) (f g : β → ℤ) :
    toZ ((l.map f).sum, (l.map g).sum) = (l.map fun x => toZ (f x, g x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      apply Zsqrtd.ext <;> simp [toZ]

theorem tt_entry (B : ℕ) (first : Bool) (S : ℕ) (p : Part) (hp : partOK p = true) :
    (prePart B first S p).tt.length = numPos p.dims ∧ ∀ j < numPos p.dims,
      toZ ((prePart B first S p).tt.getD j (0, 0)) =
        ∑ t ∈ range (ntypes p), tval p j t * ((p2 (B*S) : ℤ) : ℤ√(-3)) ^ t := by
  have hfit := (partOK_spec hp).2.2.2
  simp only [prePart]
  obtain ⟨hl, hg⟩ := combine2_spec (numPos p.dims)
    ((p.keys.zip (p.counts.map fun c => horner (p2 (B*S)) (c.map Int.ofNat))).map fun x =>
      (kvec 1 p.dims x.1, kvec 1 p.dims x.1,
       if (sumN p.dims - sumN x.1) % 2 = 0 then negPow3 ((sumN p.dims - sumN x.1)/2) * x.2 else 0,
       if (sumN p.dims - sumN x.1) % 2 = 1 then negPow3 ((sumN p.dims - sumN x.1)/2) * x.2 else 0))
    (by
        intro e he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        have hf := hfit _ (mem_keys_of_mem_zip' hx)
        exact ⟨(kvec1_spec _ _ hf).1, (kvec1_spec _ _ hf).1⟩)
  refine ⟨hl, fun j hj => ?_⟩
  rw [hg j hj, List.map_map, List.map_map, toZ_sum]
  unfold tval
  rw [← kp_sum p hp]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  simp only [Function.comp_apply]
  rw [(kvec1_spec _ _ (hfit _ (mem_keys_of_mem_zip' hx))).2 j hj, θ_pow]
  unfold negPow3
  generalize (-3 : ℤ) ^ ((sumN p.dims - sumN x.1) / 2) = c
  rcases Nat.mod_two_eq_zero_or_one (sumN p.dims - sumN x.1) with h | h
  · simp only [h, if_true, show (0 : ℕ) ≠ 1 by norm_num, if_false]
    apply Zsqrtd.ext <;> (simp [toZ]; try ring)
  · simp only [h, if_true, show (1 : ℕ) ≠ 0 by norm_num, if_false]
    apply Zsqrtd.ext <;> (simp [toZ, θ]; try ring)

theorem wt_horner (B : ℕ) (first : Bool) (S : ℕ) (p : Part) (hp : partOK p = true) (r : ℕ)
    (hr : r < 2) (z : ℤ) :
    horner z ((prePart B first S p).wt.getD r []) =
      ∑ t ∈ range (ntypes p),
        keySum p t (fun u => if (!first || u.headD 0 == r) = true then z ^ sumN u else 0) *
          (p2 (B*S)) ^ t := by
  have hfit := (partOK_spec hp).2.2.2
  have hw : (prePart B first S p).wt.getD r [] = combine (sumN p.dims + 1)
      ((p.keys.zip (p.counts.map fun c => horner (p2 (B*S)) (c.map Int.ofNat))).map fun x =>
        (unitVec (sumN p.dims) (sumN x.1), if (!first || x.1.headD 0 == r) = true then x.2 else 0)) := by
    simp only [prePart]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
  rw [hw]
  obtain ⟨hl, hg⟩ := combine_spec (sumN p.dims + 1)
    ((p.keys.zip (p.counts.map fun c => horner (p2 (B*S)) (c.map Int.ofNat))).map fun x =>
      (unitVec (sumN p.dims) (sumN x.1), if (!first || x.1.headD 0 == r) = true then x.2 else 0))
    (by
      intro e he
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
      exact unitVec_length _ _)
  rw [horner_eq, hl, sum_congr rfl fun d hd => by rw [hg d (mem_range.1 hd)]]
  simp_rw [← List.sum_map_mul_right]
  rw [← list_sum_finset_comm, ← kp_sum_int p hp, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  simp only [Function.comp_apply]
  have hle : sumN x.1 < sumN p.dims + 1 :=
    Nat.lt_succ_of_le (fits_sumN (hfit _ (mem_keys_of_mem_zip' hx)))
  rw [sum_eq_single_of_mem (sumN x.1) (mem_range.2 hle)]
  · rw [unitVec_getD hle, if_pos rfl]
    split_ifs <;> ring
  · intro d hd hne
    rw [unitVec_getD (mem_range.1 hd), if_neg hne]
    ring

/-! ## Products over the parts -/

theorem p2_pow (B S t : ℕ) : (p2 (B*S)) ^ t = (p2 B) ^ (S*t) := by
  simp [p2, pow_mul]

theorem p2_pow_cast (B S t : ℕ) :
    ((p2 (B*S) : ℤ) : ℤ√(-3)) ^ t = ((p2 B : ℤ) : ℤ√(-3)) ^ (S*t) := by
  rw [← Int.cast_pow, ← Int.cast_pow, p2_pow]

theorem pack_mt (B : ℕ) (φ : ℤ × ℤ → ℤ) (f : Part → ℕ → ℕ → ℤ)
    (hφ : ∀ (first : Bool) (S : ℕ) (p : Part), partOK p = true → ∀ j < numPos p.dims,
      φ ((prePart B first S p).mt.getD j (0, 0)) =
        ∑ t ∈ range (ntypes p), f p j t * (p2 B) ^ (S*t)) :
    ∀ (ps : List Part) (first : Bool) (S : ℕ) (js : List ℕ), (∀ p ∈ ps, partOK p = true) →
      List.Forall₂ (fun p j => j < numPos p.dims) ps js →
      tprodF (0, 0) φ ((pres B first ps S).map Pre.mt) js =
        ∑ col ∈ range (gridSize ps), prodParts f ps js (digits ps col) * (p2 B) ^ (S*col)
  | [], _, S, [], _, _ => by simp [pres, tprodF, gridSize, prodParts]
  | [], _, _, _ :: _, _, h => by cases h
  | _ :: _, _, _, [], _, h => by cases h
  | p :: ps, first, S, j :: js, hps, hjs => by
      obtain ⟨hj, hjs'⟩ := List.forall₂_cons.1 hjs
      have hp := hps p (by simp)
      simp only [pres, List.map_cons, tprodF]
      rw [hφ first S p hp j hj,
        pack_mt B φ f hφ ps false (S * ntypes p) js (fun q hq => hps q (by simp [hq])) hjs',
        kron_step _ _ _ _ (partOK_spec hp).1]
      rfl

theorem pack_m4 (B : ℕ) (ps : List Part) (S : ℕ) (js : List ℕ) (first : Bool)
    (hps : ∀ p ∈ ps, partOK p = true) (hjs : List.Forall₂ (fun p j => j < numPos p.dims) ps js) :
    tprodF (0, 0) (fun v : ℤ × ℤ => v.1) ((pres B first ps S).map Pre.mt) js =
      ∑ col ∈ range (gridSize ps), prodParts mval ps js (digits ps col) * (p2 B) ^ (S*col) :=
  pack_mt B _ mval (fun first S p hp j hj => by
    rw [(mt_entry B first S p hp).2 j hj]
    simp only [p2_pow]) ps first S js hps hjs

theorem pack_del (B : ℕ) (ps : List Part) (S : ℕ) (js : List ℕ) (first : Bool)
    (hps : ∀ p ∈ ps, partOK p = true) (hjs : List.Forall₂ (fun p j => j < numPos p.dims) ps js) :
    tprodF (0, 0) (fun v : ℤ × ℤ => v.2) ((pres B first ps S).map Pre.mt) js =
      ∑ col ∈ range (gridSize ps), prodParts dval ps js (digits ps col) * (p2 B) ^ (S*col) :=
  pack_mt B _ dval (fun first S p hp j hj => by
    rw [(mt_entry B first S p hp).2 j hj]
    simp only [p2_pow]) ps first S js hps hjs

theorem pack_tt (B : ℕ) :
    ∀ (ps : List Part) (first : Bool) (S : ℕ) (js : List ℕ), (∀ p ∈ ps, partOK p = true) →
      List.Forall₂ (fun p j => j < numPos p.dims) ps js →
      tprodF (0, 0) toZ ((pres B first ps S).map Pre.tt) js =
        ∑ col ∈ range (gridSize ps),
          prodParts tval ps js (digits ps col) * ((p2 B : ℤ) : ℤ√(-3)) ^ (S*col)
  | [], _, S, [], _, _ => by simp [pres, tprodF, gridSize, prodParts]
  | [], _, _, _ :: _, _, h => by cases h
  | _ :: _, _, _, [], _, h => by cases h
  | p :: ps, first, S, j :: js, hps, hjs => by
      obtain ⟨hj, hjs'⟩ := List.forall₂_cons.1 hjs
      have hp := hps p (by simp)
      simp only [pres, List.map_cons, tprodF]
      rw [(tt_entry B first S p hp).2 j hj,
        pack_tt B ps false (S * ntypes p) js (fun q hq => hps q (by simp [hq])) hjs']
      simp only [p2_pow_cast]
      rw [kron_step _ _ _ _ (partOK_spec hp).1]
      rfl

theorem pack_lprod (B : ℕ) (r : ℕ) (hr : r < 2) (z : ℤ) :
    ∀ (ps : List Part) (first : Bool) (S : ℕ), (∀ p ∈ ps, partOK p = true) →
      lprod (pres B first ps S) r z =
        ∑ col ∈ range (gridSize ps), lsemF r z first ps (digits ps col) * (p2 B) ^ (S*col)
  | [], _, S, _ => by simp [pres, lprod, gridSize, lsemF]
  | p :: ps, first, S, hps => by
      have hp := hps p (by simp)
      simp only [pres, lprod]
      rw [wt_horner B first S p hp r hr z,
        pack_lprod B r hr z ps false (S * ntypes p) (fun q hq => hps q (by simp [hq]))]
      simp only [p2_pow]
      rw [kron_step _ _ _ _ (partOK_spec hp).1]
      rfl

/-! ## Reversed tables -/

theorem tprodF_append {α : Type} {R : Type*} [CommRing R] (zero : α) (φ : α → R) (a : List α)
    (j : ℕ) : ∀ (as : List (List α)) (js : List ℕ), as.length = js.length →
      tprodF zero φ (as ++ [a]) (js ++ [j]) = tprodF zero φ as js * φ (a.getD j zero)
  | [], [], _ => by simp [tprodF]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: as, i :: js, h => by
      simp only [List.cons_append, tprodF]
      rw [tprodF_append zero φ a j as js (by simpa using h)]
      ring

theorem tprodF_reverse {α : Type} {R : Type*} [CommRing R] (zero : α) (φ : α → R) :
    ∀ (as : List (List α)) (js : List ℕ), as.length = js.length →
      tprodF zero φ as.reverse js.reverse = tprodF zero φ as js
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, j :: js, h => by
      simp only [List.reverse_cons]
      rw [tprodF_append zero φ a j _ _ (by simpa using h),
        tprodF_reverse zero φ as js (by simpa using h), tprodF]
      ring

theorem pres_length (B : ℕ) : ∀ (ps : List Part) (first : Bool) (S : ℕ),
    (pres B first ps S).length = ps.length
  | [], _, _ => rfl
  | _ :: ps, _, _ => by simp [pres, pres_length B ps]

end Bound27.Check
