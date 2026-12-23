import Bound27.CheckSem
import Bound27.MacWilliams
import Bound27.Positivity
import Bound27.LinkBox

/-!
# From a code to the rows of a system

A code *realizes* a system when its split weight enumerator, scaled by a
positive constant, is a nonnegative combination of the columns. Then the
split MacWilliams identity and the pure-state tests give the rows `mrow` and
`trow`, and the columns give the target `L_{s,k}` of the code.
-/

namespace Bound27
open Theory.HermitianCode Check

/-- The flat list of group sizes, part by part. -/
def flatDims (s : Sys) : List ℕ := (s.parts.map Part.dims).flatten

/-- `∑_k [keys_k = u] counts_k(t)`. -/
def partCnt (p : Part) (u : List ℕ) (t : ℕ) : ℕ :=
  ((p.keys.zip p.counts).map fun x => if x.1 = u then x.2.getD t 0 else 0).sum

/-- The number of words of flat split weight `w` in a coset whose types are `ts`. -/
def partsCount : List Part → List ℕ → List ℕ → ℕ
  | [], w, _ => if w = [] then 1 else 0
  | p :: ps, w, t :: ts => partCnt p (w.take p.dims.length) t * partsCount ps (w.drop p.dims.length) ts
  | _ :: _, _, [] => 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `L_{s,k}` of a code with a root site. -/
noncomputable def Lcode (D : Code ι) [Fintype D] (root : ι) (N : ℕ) (sign : Bool) (k : ℕ) : ℤ :=
  ∑ x : D, ell N sign k (if x.val root = 0 then 0 else 1) (weight x.val)

/-- The code `D`, with groups `g` and root `root`, realizes the system `s`
with column weights `y`: the split weight enumerator times `scale` is the
`y`-combination of the columns. -/
structure Realizes (D : Code ι) [Fintype D] (s : Sys) {b : ℕ} (g : ι → Fin b) (root : ι)
    (scale : ℕ) (y : ℕ → ℤ) : Prop where
  selfDual : SelfDual D
  length : (flatDims s).length = b
  sizes : ∀ i : Fin b, (group g i).card = (flatDims s).getD i 0
  root : (g root).val = 0
  card : s.N = Fintype.card ι
  nonneg : ∀ c ∈ s.cols, 0 ≤ y c
  decomp : ∀ w : Fin b → ℕ, (scale : ℤ) * splitCount D g w =
    (s.cols.map fun c => y c * partsCount s.parts (List.ofFn w) (digits s.parts c)).sum

variable {D : Code ι} [Fintype D] {s : Sys} {b : ℕ} {g : ι → Fin b} {root : ι} {scale : ℕ}
  {y : ℕ → ℤ}

open Finset

/-! ## Expanding a column as a sum over the box -/

theorem partsCount_cons_append (p : Part) (ps : List Part) (u v : List ℕ) (t : ℕ)
    (ts : List ℕ) (hu : u.length = p.dims.length) :
    partsCount (p :: ps) (u ++ v) (t :: ts) = partCnt p u t * partsCount ps v ts := by
  simp only [partsCount, List.take_left' hu, List.drop_left' hu]

/-- A sum over one key per part, of a function of the concatenated keys, is a
sum over the box weighted by `partsCount`. -/
theorem colSumR_box {α : Type*} [CommRing α] (ps : List Part)
    (hok : ∀ p ∈ ps, partOK p = true) (f : List (List ℕ) → α) (F : List ℕ → α) (ts : List ℕ)
    (hf : ∀ ws, List.Forall₂ (fun w p => w ∈ p.keys) ws ps → f ws = F ws.flatten) :
    colSumR f ps ts =
      ∑ l ∈ box (ps.map Part.dims).flatten, ((partsCount ps l ts : ℤ) : α) * F l := by
  induction ps generalizing f F ts with
  | nil =>
    have h0 := hf [] List.Forall₂.nil
    simp [colSumR, box, partsCount, h0]
  | cons p ps ih =>
    cases ts with
    | nil => simp [colSumR, partsCount]
    | cons t ts =>
      have hp : partOK p = true := hok p (by simp)
      have hps : ∀ q ∈ ps, partOK q = true := fun q hq => hok q (by simp [hq])
      have hkey : ∀ x ∈ p.keys.zip p.counts, x.1 ∈ box p.dims := fun x hx =>
        mem_box.mpr (partOK_key hp (List.of_mem_zip hx).1)
      have e1 : colSumR f (p :: ps) (t :: ts) =
          ((p.keys.zip p.counts).map fun x => (((x.2.getD t 0 : ℕ) : ℤ) : α) *
            ∑ v ∈ box (ps.map Part.dims).flatten,
              ((partsCount ps v ts : ℤ) : α) * F (x.1 ++ v)).sum := by
        simp only [colSumR]
        congr 1
        apply List.map_congr_left
        intro x hx
        congr 1
        apply ih hps
        intro ws hws
        rw [hf (x.1 :: ws) (List.Forall₂.cons (List.of_mem_zip hx).1 hws)]
        rfl
      have e2 : ∀ u ∈ box p.dims, ∑ v ∈ box (ps.map Part.dims).flatten,
            ((partsCount (p :: ps) (u ++ v) (t :: ts) : ℤ) : α) * F (u ++ v)
          = ((p.keys.zip p.counts).map fun x =>
              if x.1 = u then (((x.2.getD t 0 : ℕ) : ℤ) : α) else 0).sum *
            ∑ v ∈ box (ps.map Part.dims).flatten,
              ((partsCount ps v ts : ℤ) : α) * F (u ++ v) := by
        intro u hu
        have hl : u.length = p.dims.length := length_of_mem_box hu
        have hc : (((partCnt p u t : ℕ) : ℤ) : α) = ((p.keys.zip p.counts).map fun x =>
            if x.1 = u then (((x.2.getD t 0 : ℕ) : ℤ) : α) else 0).sum := by
          rw [partCnt, natCast_list_sum_map]
          congr 1
          apply List.map_congr_left
          intro x _
          split_ifs <;> simp
        rw [← hc, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [partsCount_cons_append p ps u v t ts hl]
        push_cast
        ring
      rw [e1, List.map_cons, List.flatten_cons, sum_box_append, sum_congr rfl e2]
      simp only [← List.sum_map_mul_right]
      rw [← list_sum_finset_sum]
      congr 1
      apply List.map_congr_left
      intro x hx
      simp only [ite_mul, zero_mul]
      rw [sum_ite_eq, if_pos (hkey x hx)]

theorem splitCount_eq (w : Fin b → ℕ) :
    splitCount D g w = (univ.filter fun x : D => profile g x.val = w).card := by
  unfold splitCount
  convert rfl

theorem ofFn_getD (l : List ℕ) (hl : l.length = b) :
    List.ofFn (fun i : Fin b => l.getD i 0) = l := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem sysOK_partOK {s : Sys} (hs : sysOK s = true) : ∀ p ∈ s.parts, partOK p = true := by
  simp only [sysOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  exact hs.1.1.1.2

/-- The `y`-combination of the box expansions of the columns is `scale` times
the sum over the words of the code. -/
theorem Realizes.core {α : Type*} [CommRing α] (hR : Realizes D s g root scale y)
    (F : List ℕ → α) :
    (s.cols.map fun c => ((y c : ℤ) : α) * ∑ l ∈ box (flatDims s),
        ((partsCount s.parts l (digits s.parts c) : ℤ) : α) * F l).sum
      = (scale : α) * ∑ x : D, F (List.ofFn (profile g x.val)) := by
  have h1 : (s.cols.map fun c => ((y c : ℤ) : α) * ∑ l ∈ box (flatDims s),
        ((partsCount s.parts l (digits s.parts c) : ℤ) : α) * F l).sum
      = ∑ l ∈ box (flatDims s), (((s.cols.map fun c =>
          y c * (partsCount s.parts l (digits s.parts c) : ℤ)).sum : ℤ) : α) * F l := by
    simp only [mul_sum]
    rw [list_sum_finset_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [cast_list_sum_map, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro c _
    push_cast
    ring
  have h2 : ∀ l ∈ box (flatDims s), (s.cols.map fun c =>
      y c * (partsCount s.parts l (digits s.parts c) : ℤ)).sum
        = scale * splitCount D g (fun i => l.getD i 0) := by
    intro l hl
    rw [hR.decomp, ofFn_getD l ((length_of_mem_box hl).trans hR.length)]
  have maps : ∀ x ∈ (univ : Finset D), List.ofFn (profile g x.val) ∈ box (flatDims s) := by
    intro x _
    rw [mem_box, List.forall₂_iff_get]
    refine ⟨by simp [hR.length], fun i h1 h2 => ?_⟩
    have hs := hR.sizes ⟨i, by simpa using h1⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hs
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rw [← hs]
    exact profile_le_card g x.val _
  have h3 : ∑ x : D, F (List.ofFn (profile g x.val))
      = ∑ l ∈ box (flatDims s), (splitCount D g (fun i => l.getD i 0) : α) * F l := by
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun l hl => ?_
    have hlen : l.length = b := (length_of_mem_box hl).trans hR.length
    have e : (univ.filter fun x : D => List.ofFn (profile g x.val) = l)
        = univ.filter fun x : D => profile g x.val = fun i : Fin b => l.getD i 0 := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      conv_lhs => rw [← ofFn_getD l hlen]
      exact List.ofFn_inj
    rw [sum_congr rfl fun x hx => congrArg F (mem_filter.mp hx).2, sum_const, nsmul_eq_mul, e,
      splitCount_eq]
  rw [h1, h3, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [h2 l hl]
  push_cast
  ring

/-- The rows of a product of per-part key sums of a product over groups. -/
theorem Realizes.prodParts_sum {α : Type*} [CommRing α] (hR : Realizes D s g root scale y)
    (hs : sysOK s = true) (K : ℕ → ℕ → ℕ → α) (G : Part → ℕ → List ℕ → α)
    (hG : ∀ p ∈ s.parts, ∀ j, ∀ u ∈ p.keys, G p j u = kprodR K p.dims u (posDigits p.dims j))
    (js : List ℕ) (hj : js.length = s.parts.length) :
    (s.cols.map fun c => ((y c : ℤ) : α) *
        prodParts (fun p j t => keySum p t (G p j)) s.parts js (digits s.parts c)).sum
      = (scale : α) * ∑ x : D, ∏ i : Fin b,
          K (group g i).card (profile g x.val i) ((flatPos s.parts js).getD i 0) := by
  have hok : ∀ p ∈ s.parts, partOK p = true := sysOK_partOK hs
  have hc := hR.core (fun l => kprodR K (flatDims s) l (flatPos s.parts js))
  beta_reduce at hc
  have e1 : ∀ x : D, ∏ i : Fin b,
      K (group g i).card (profile g x.val i) ((flatPos s.parts js).getD i 0)
        = kprodR K (flatDims s) (List.ofFn (profile g x.val)) (flatPos s.parts js) := by
    intro x
    rw [kprodR_ofFn K _ _ _ hR.length ((length_flatPos _ _ hj).trans hR.length)]
    refine prod_congr rfl fun i _ => ?_
    rw [hR.sizes i]
  simp only [e1]
  rw [← hc]
  congr 1
  apply List.map_congr_left
  intro c _
  congr 1
  rw [prodParts_keySum G _ _ _ hj (length_digits _ _),
    colSumR_box s.parts hok _ (fun l => kprodR K (flatDims s) l (flatPos s.parts js))]
  · rfl
  · intro ws hws
    exact prodG_kprodR K G s.parts hok hG js hj ws hws

theorem Realizes.mrows (hR : Realizes D s g root scale y) (hs : sysOK s = true) :
    ∀ js, validPos s js → (s.cols.map fun c => y c * mrow s js c).sum = 0 := by
  intro js hjs
  have hj : js.length = s.parts.length := hjs.length_eq.symm
  have hok := sysOK_partOK hs
  have hM : (s.cols.map fun c => y c * prodParts mval s.parts js (digits s.parts c)).sum
      = (scale : ℤ) * ∑ x : D, ∏ i : Fin b,
          kraw4 (group g i).card (profile g x.val i) ((flatPos s.parts js).getD i 0) :=
    hR.prodParts_sum hs (fun n u j => kraw4 n u j)
      (fun p j u => kprod kraw4 p.dims u (posDigits p.dims j))
      (fun _ _ _ _ _ => kprod_eq_kprodR _ _ _ _) js hj
  have hD : (s.cols.map fun c => y c * prodParts dval s.parts js (digits s.parts c)).sum
      = (scale : ℤ) * ∑ x : D, ∏ i : Fin b,
          (if profile g x.val i = (flatPos s.parts js).getD i 0 then (1:ℤ) else 0) :=
    hR.prodParts_sum hs (fun _ u j => if u = j then (1:ℤ) else 0)
      (fun p j u => if u = posDigits p.dims j then 1 else 0)
      (fun p hp _ _ hu => (kprodR_ite _ _ _ (partOK_key (hok p hp) hu).length_eq
        (length_posDigits _ _)).symm) js hj
  rw [split_macwilliams hR.selfDual] at hM
  have e : ∀ x : D, (∏ i : Fin b,
      (if profile g x.val i = (flatPos s.parts js).getD i 0 then (1:ℤ) else 0))
        = if profile g x.val = (fun i : Fin b => (flatPos s.parts js).getD i 0) then 1 else 0 := by
    intro x
    rw [prod_boole]
    by_cases h : profile g x.val = (fun i : Fin b => (flatPos s.parts js).getD i 0)
    · rw [if_pos h, if_pos (fun i _ => congrFun h i)]
    · rw [if_neg h, if_neg (fun h' => h (funext fun i => h' i (mem_univ i)))]
  rw [sum_congr rfl fun x _ => e x, sum_boole, ← splitCount_eq] at hD
  have e2 : (s.cols.map fun c => y c * mrow s js c) = s.cols.map fun c =>
      y c * prodParts mval s.parts js (digits s.parts c)
        - 2 ^ s.N * (y c * prodParts dval s.parts js (digits s.parts c)) := by
    apply List.map_congr_left
    intro c _
    simp only [mrow]
    ring
  rw [e2, list_sum_map_sub, List.sum_map_mul_left, hM, hD, hR.card]
  ring

theorem Realizes.trows (hR : Realizes D s g root scale y) (hs : sysOK s = true) :
    ∀ js, validPos s js → 0 ≤ (s.cols.map fun c => y c * trow s js c).sum := by
  intro js hjs
  have hj : js.length = s.parts.length := hjs.length_eq.symm
  have hok := sysOK_partOK hs
  have hN := hR.selfDual.half
  have hT : (s.cols.map fun c => ((y c : ℤ) : ℤ√(-3)) *
        prodParts tval s.parts js (digits s.parts c)).sum
      = (scale : ℤ√(-3)) * ∑ x : D, ∏ i : Fin b,
          (θ ^ ((group g i).card - profile g x.val i) *
            ((kraw (group g i).card (profile g x.val i) ((flatPos s.parts js).getD i 0) : ℤ) :
              ℤ√(-3))) :=
    hR.prodParts_sum hs (fun n u j => θ ^ (n - u) * ((kraw n u j : ℤ) : ℤ√(-3)))
      (fun p j u => θ ^ (sumN p.dims - sumN u) *
        ((kprod kraw p.dims u (posDigits p.dims j) : ℤ) : ℤ√(-3)))
      (fun p hp _ _ hu => (kprodR_theta (partOK_key (hok p hp) hu) _
        (length_posDigits _ _)).symm) js hj
  have hword : ∀ x : D, ∏ i : Fin b,
      (θ ^ ((group g i).card - profile g x.val i) *
        ((kraw (group g i).card (profile g x.val i) ((flatPos s.parts js).getD i 0) : ℤ) :
          ℤ√(-3)))
      = (((-3 : ℤ) ^ ((Fintype.card ι - weight x.val) / 2) *
          ∏ i : Fin b, kraw (group g i).card (profile g x.val i)
            ((flatPos s.parts js).getD i 0) : ℤ) : ℤ√(-3)) := by
    intro x
    have hev := even_weight hR.selfDual.iso x
    have hle := weight_le x.val
    rw [prod_mul_distrib, prod_pow_eq_pow_sum,
      sum_tsub_distrib _ (fun i _ => profile_le_card g x.val i), sum_group_card, sum_profile]
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι - weight x.val = 2 * m :=
      ⟨(Fintype.card ι - weight x.val) / 2, by omega⟩
    rw [hm, show 2 * m / 2 = m by omega, pow_mul, θ_sq]
    push_cast
    rfl
  have hT' : (s.cols.map fun c => y c * (prodParts tval s.parts js (digits s.parts c)).re).sum
      = scale * ∑ x : D, (-3 : ℤ) ^ ((Fintype.card ι - weight x.val) / 2) *
          ∏ i : Fin b, kraw (group g i).card (profile g x.val i)
            ((flatPos s.parts js).getD i 0) := by
    have h1 := congrArg Zsqrtd.re hT
    rw [re_list_sum_map, sum_congr rfl fun x _ => hword x, ← Int.cast_sum] at h1
    rw [h1, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.re_intCast,
      Zsqrtd.im_intCast]
    ring
  have e : (s.cols.map fun c => y c * trow s js c).sum = sgnN s.N *
      (s.cols.map fun c => y c * (prodParts tval s.parts js (digits s.parts c)).re).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro c _
    simp only [trow]
    ring
  rw [e, hT']
  have hpos := split_positive hR.selfDual.iso g (fun i => (flatPos s.parts js).getD i 0)
  have key : (3:ℤ) ^ (s.N / 2) * (sgnN s.N * ∑ x : D,
      (-3 : ℤ) ^ ((Fintype.card ι - weight x.val) / 2) *
        ∏ i : Fin b, kraw (group g i).card (profile g x.val i) ((flatPos s.parts js).getD i 0))
      = ∑ x : D, (-1 : ℤ) ^ (weight x.val / 2) * 3 ^ (Fintype.card ι - weight x.val / 2)
          * ∏ i, kraw (group g i).card (profile g x.val i) ((flatPos s.parts js).getD i 0) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [hR.card, ← sign_identity (Fintype.card ι) (weight x.val) (by omega)
      (even_weight hR.selfDual.iso x) (weight_le x.val)]
    ring
  have h3 : 0 < (3:ℤ) ^ (s.N / 2) := by positivity
  rw [← key] at hpos
  have h4 := (mul_nonneg_iff_of_pos_left h3).mp hpos
  calc (0:ℤ) ≤ (scale : ℤ) * (sgnN s.N * ∑ x : D,
      (-3 : ℤ) ^ ((Fintype.card ι - weight x.val) / 2) *
        ∏ i : Fin b, kraw (group g i).card (profile g x.val i)
          ((flatPos s.parts js).getD i 0)) := mul_nonneg (by positivity) h4
    _ = _ := by ring

theorem Realizes.lsum (hR : Realizes D s g root scale y) (hs : sysOK s = true)
    (sign : Bool) (k : ℕ) :
    (s.cols.map fun c => y c * lsem s sign k c).sum = scale * Lcode D root s.N sign k := by
  have hok := sysOK_partOK hs
  obtain ⟨p₀, ps, hps, hd⟩ : ∃ p₀ ps, s.parts = p₀ :: ps ∧ p₀.dims.headD 0 = 1 := by
    simp only [sysOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    have hlen := hs.1.1.1.1.1.1.2
    have hhead := hs.1.1.1.1.1.2
    cases hp : s.parts with
    | nil => rw [hp] at hlen; simp at hlen
    | cons p₀ ps => rw [hp] at hhead; exact ⟨p₀, ps, rfl, hhead⟩
  obtain ⟨d, ds, hdd⟩ : ∃ d ds, p₀.dims = d :: ds := by
    cases h : p₀.dims with
    | nil => rw [h] at hd; simp at hd
    | cons d ds => exact ⟨d, ds, rfl⟩
  rw [hdd] at hd
  simp only [List.headD_cons] at hd
  subst hd
  have hF : ∀ ws, List.Forall₂ (fun w p => w ∈ p.keys) ws s.parts →
      ell s.N sign k ((ws.headD []).headD 0) (sumN (ws.map sumN))
        = ell s.N sign k (ws.flatten.headD 0) (sumN ws.flatten) := by
    intro ws hws
    rw [hps] at hws
    match ws, hws with
    | w :: ws', .cons hw0 _ =>
      have hl : w.length = p₀.dims.length :=
        (partOK_key (hok p₀ (by simp [hps])) hw0).length_eq
      rw [hdd] at hl
      obtain ⟨a, w', rfl⟩ : ∃ a w', w = a :: w' := by
        cases w with
        | nil => simp at hl
        | cons a w' => exact ⟨a, w', rfl⟩
      rw [sumN_map_sumN]
      rfl
  have hlsem : ∀ c, lsem s sign k c = ∑ l ∈ box (flatDims s),
      (partsCount s.parts l (digits s.parts c) : ℤ) * ell s.N sign k (l.headD 0) (sumN l) := by
    intro c
    rw [lsem, colSum_eq_colSumR]
    exact colSumR_box s.parts hok _ (fun l => ell s.N sign k (l.headD 0) (sumN l)) _ hF
  have hc : (s.cols.map fun c => y c * ∑ l ∈ box (flatDims s),
        (partsCount s.parts l (digits s.parts c) : ℤ) * ell s.N sign k (l.headD 0) (sumN l)).sum
      = scale * ∑ x : D, ell s.N sign k ((List.ofFn (profile g x.val)).headD 0)
          (sumN (List.ofFn (profile g x.val))) :=
    hR.core (α := ℤ) (fun l => ell s.N sign k (l.headD 0) (sumN l))
  have hflat : flatDims s = 1 :: (ds ++ (ps.map Part.dims).flatten) := by
    simp [flatDims, hps, hdd]
  have hb : 0 < b := by
    rw [← hR.length, hflat]
    simp
  have hroot : (group g ⟨0, hb⟩).card = 1 := by
    rw [hR.sizes, hflat]
    rfl
  rw [List.map_congr_left (fun c _ => by rw [hlsem c]), hc, Lcode]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [headD_ofFn _ hb, profile_root g x.val ⟨0, hb⟩ (Fin.ext hR.root) hroot, sumN_eq_sum,
    List.sum_ofFn, sum_profile]

end Bound27
