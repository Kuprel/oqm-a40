import Bound27.CheckSoundPack
import Bound27.CheckSoundMask

/-!
# Soundness of the checker

For one certificate the packed residual is `∑_{col < G} slot col * X^col`,
every slot is below `2^(bits-1)` in absolute value, so the mask test gives
`slot col ≥ 0` on the kept columns, and summing against `x` gives the target.
-/

namespace Bound27.Check
open Theory.HermitianCode Finset

/-! ## Slots -/

/-- `∑_rows λ mrow` at a column. -/
def slotM (s : Sys) (t : RTree) (col : ℕ) : ℤ := ((rowsT t).map fun y => y.1 * mrow s y.2.reverse col).sum

/-- `∑_rows λ trow` at a column. -/
def slotT (s : Sys) (t : RTree) (col : ℕ) : ℤ := ((rowsT t).map fun y => y.1 * trow s y.2.reverse col).sum

/-- The value of the residual of a certificate at a column. -/
def slot (s : Sys) (c : Cert) (den : ℕ) (col : ℕ) : ℤ :=
  c.d * (den * lsem s c.sign c.k col) -
    den * (slotM s c.mrows col + slotT s c.trows col + c.capMult * caprow s col)

/-! ## List algebra -/

theorem list_sum_sub' {β : Type*} (l : List β) (f g : β → ℤ) :
    (l.map fun y => f y - g y).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem rows_pack {β : Type*} (l : List β) (w : β → ℤ) (P : β → ℕ → ℤ) (X : ℤ) (G : ℕ) :
    (l.map fun y => w y * ∑ col ∈ range G, P y col * X ^ col).sum =
      ∑ col ∈ range G, (l.map fun y => w y * P y col).sum * X ^ col := by
  simp_rw [mul_sum, ← List.sum_map_mul_right]
  rw [list_sum_finset_comm]
  refine sum_congr rfl fun col _ => congrArg List.sum (List.map_congr_left fun y _ => ?_)
  ring

theorem cols_rows {β : Type*} (cols : List ℕ) (rows : List β) (x : ℕ → ℤ) (w : β → ℤ)
    (f : β → ℕ → ℤ) :
    (cols.map fun col => x col * (rows.map fun y => w y * f y col).sum).sum =
      (rows.map fun y => w y * (cols.map fun col => x col * f y col).sum).sum := by
  calc (cols.map fun col => x col * (rows.map fun y => w y * f y col).sum).sum
      = (cols.map fun col => (rows.map fun y => x col * (w y * f y col)).sum).sum := by
        refine congrArg List.sum (List.map_congr_left fun col _ => ?_)
        rw [List.sum_map_mul_left]
    _ = (rows.map fun y => (cols.map fun col => x col * (w y * f y col)).sum).sum :=
        list_sum_comm _ _ _
    _ = _ := by
        refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun col _ => ?_)
        ring

theorem abs_rows_le {β : Type*} (l : List β) (w f : β → ℤ) (K : ℤ) (hK : ∀ y ∈ l, |f y| ≤ K) :
    |(l.map fun y => w y * f y).sum| ≤ ((l.map fun y => (w y).natAbs).sum : ℕ) * K := by
  calc |(l.map fun y => w y * f y).sum| ≤ (l.map fun y => |w y * f y|).sum := abs_list_sum_le _ _
    _ ≤ (l.map fun y => ((w y).natAbs : ℤ) * K).sum := List.sum_le_sum fun y hy => by
        rw [abs_mul, Int.natCast_natAbs]
        exact mul_le_mul_of_nonneg_left (hK y hy) (abs_nonneg _)
    _ = _ := by
        rw [List.sum_map_mul_right]
        push_cast
        simp only [List.map_map, Function.comp_def, Int.natCast_natAbs]

/-- The real part as an additive map. -/
def reHom : ℤ√(-3) →+ ℤ where
  toFun := Zsqrtd.re
  map_zero' := Zsqrtd.re_zero
  map_add' := Zsqrtd.re_add

theorem re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ√(-3)) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum reHom f s

theorem re_list_sum {β : Type*} (l : List β) (f : β → ℤ√(-3)) :
    (l.map f).sum.re = (l.map fun x => (f x).re).sum := by
  have := map_list_sum reHom (l.map f)
  rw [List.map_map] at this
  exact this

/-! ## The packed rows -/

theorem valid_of_nps (s : Sys) (js : List ℕ)
    (h : List.Forall₂ (fun np j => j < np) (tabs s).nps js) :
    validPos s js.reverse ∧ js.reverse.length = s.parts.length := by
  have h' : List.Forall₂ (fun np j => j < np) (s.parts.map fun p => numPos p.dims) js.reverse := by
    rw [← List.forall₂_reverse_iff, List.reverse_reverse]; exact h
  rw [List.forall₂_map_left_iff] at h'
  exact ⟨h', (List.Forall₂.length_eq h').symm⟩

theorem rowM_pack (s : Sys) (hps : ∀ p ∈ s.parts, partOK p = true) (js : List ℕ)
    (hjs : List.Forall₂ (fun np j => j < np) (tabs s).nps js) :
    tprodF (0, 0) (fun v : ℤ × ℤ => v.1) (tabs s).mt js =
      ∑ col ∈ range (gridSize s.parts),
        prodParts mval s.parts js.reverse (digits s.parts col) * (p2 s.bits) ^ col := by
  obtain ⟨hv, hl⟩ := valid_of_nps s js hjs
  have hrev := tprodF_reverse (0, 0) (fun v : ℤ × ℤ => v.1)
    ((pres s.bits true s.parts 1).map Pre.mt) js.reverse (by simp [pres_length, hl])
  rw [List.reverse_reverse] at hrev
  show tprodF (0, 0) _ ((pres s.bits true s.parts 1).map Pre.mt).reverse js = _
  rw [hrev, pack_m4 s.bits s.parts 1 js.reverse true hps hv]
  simp only [one_mul]

theorem rowD_pack (s : Sys) (hps : ∀ p ∈ s.parts, partOK p = true) (js : List ℕ)
    (hjs : List.Forall₂ (fun np j => j < np) (tabs s).nps js) :
    tprodF (0, 0) (fun v : ℤ × ℤ => v.2) (tabs s).mt js =
      ∑ col ∈ range (gridSize s.parts),
        prodParts dval s.parts js.reverse (digits s.parts col) * (p2 s.bits) ^ col := by
  obtain ⟨hv, hl⟩ := valid_of_nps s js hjs
  have hrev := tprodF_reverse (0, 0) (fun v : ℤ × ℤ => v.2)
    ((pres s.bits true s.parts 1).map Pre.mt) js.reverse (by simp [pres_length, hl])
  rw [List.reverse_reverse] at hrev
  show tprodF (0, 0) _ ((pres s.bits true s.parts 1).map Pre.mt).reverse js = _
  rw [hrev, pack_del s.bits s.parts 1 js.reverse true hps hv]
  simp only [one_mul]

theorem rowT_pack (s : Sys) (hps : ∀ p ∈ s.parts, partOK p = true) (js : List ℕ)
    (hjs : List.Forall₂ (fun np j => j < np) (tabs s).nps js) :
    (tprodF (0, 0) toZ (tabs s).tt js).re =
      ∑ col ∈ range (gridSize s.parts),
        (prodParts tval s.parts js.reverse (digits s.parts col)).re * (p2 s.bits) ^ col := by
  obtain ⟨hv, hl⟩ := valid_of_nps s js hjs
  have hrev := tprodF_reverse (0, 0) toZ
    ((pres s.bits true s.parts 1).map Pre.tt) js.reverse (by simp [pres_length, hl])
  rw [List.reverse_reverse] at hrev
  show (tprodF (0, 0) toZ ((pres s.bits true s.parts 1).map Pre.tt).reverse js).re = _
  rw [hrev, pack_tt s.bits s.parts true 1 js.reverse hps hv, re_finset_sum]
  refine sum_congr rfl fun col _ => ?_
  rw [one_mul, ← Int.cast_pow, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

theorem capVec_eq (B G : ℕ) : ∀ (l : List (ℕ × ℤ)), (∀ x ∈ l, x.1 < G) →
    capVec B l = ∑ col ∈ range G, (l.map fun x => if x.1 = col then x.2 else 0).sum * (p2 B) ^ col
  | [], _ => by simp [capVec]
  | (i, a) :: t, h => by
      rw [capVec, capVec_eq B G t (fun x hx => h x (by simp [hx]))]
      simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
      congr 1
      rw [sum_eq_single_of_mem i (mem_range.2 (h (i, a) (by simp)))]
      · simp [p2, pow_mul]
      · intro col _ hne
        rw [if_neg (Ne.symm hne), zero_mul]

theorem caprow_abs_le (s : Sys) (col : ℕ) :
    |caprow s col| ≤ (absSum (s.capTerms.map Prod.snd) : ℤ) := by
  unfold caprow
  refine (abs_list_sum_le _ _).trans ?_
  rw [absSum_eq, List.map_map]
  refine List.sum_le_sum fun x _ => ?_
  split_ifs <;> simp

theorem flatMap_cast (l : List ℕ) :
    List.flatMap (fun a : ℕ => [((a : ℕ) : ℤ)]) l = List.map (fun a : ℕ => ((a : ℕ) : ℤ)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl

/-- The table `lp`, with the coercion of `List.range` written as a map. -/
theorem tabs_lp (s : Sys) : (tabs s).lp = [(List.range (s.N+1)).map fun (i : ℕ) =>
        lprod (pres s.bits true s.parts 1) 0 ((i : ℤ) - ((s.N/2 : ℕ) : ℤ)),
        (List.range (s.N+1)).map fun (i : ℕ) =>
        lprod (pres s.bits true s.parts 1) 1 ((i : ℤ) - ((s.N/2 : ℕ) : ℤ))] := by
  simp only [tabs, List.map_cons, List.map_nil, List.bind_eq_flatMap, List.pure_def]
  rw [flatMap_cast, List.map_map, List.map_map]
  rfl

theorem L_pack (s : Sys) (hs : SysFacts s) {sign : Bool} {k den : ℕ} {al : List (List ℤ)}
    (hi : ISpec s.N sign k den al) :
    sumZ ((al.zip (tabs s).lp).map fun x => sumZ ((x.1.zip x.2).map fun y => y.1 * y.2)) =
      ∑ col ∈ range (gridSize s.parts), ((den : ℤ) * lsem s sign k col) * (p2 s.bits) ^ col := by
  have hget : ∀ r < 2, ∀ i < s.N + 1,
      ((List.range (s.N+1)).map fun (i : ℕ) =>
        lprod (pres s.bits true s.parts 1) r ((i : ℤ) - ((s.N/2 : ℕ) : ℤ))).getD i 0 =
      ∑ col ∈ range (gridSize s.parts),
        lsemF r ((i : ℤ) - ((s.N/2 : ℕ) : ℤ)) true s.parts (digits s.parts col) * (p2 s.bits) ^ col := by
    intro r hr i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    rw [pack_lprod s.bits r hr _ s.parts true 1 hs.parts]
    simp only [one_mul]
  have e : ∀ r < 2, ∀ a : List ℤ, a.length = s.N + 1 →
      ∑ i ∈ range a.length, a.getD i 0 * ((List.range (s.N+1)).map fun (i : ℕ) =>
        lprod (pres s.bits true s.parts 1) r ((i : ℤ) - ((s.N/2 : ℕ) : ℤ))).getD i 0 =
      ∑ col ∈ range (gridSize s.parts), (∑ i ∈ range (s.N+1), a.getD i 0 *
        lsemF r ((i : ℤ) - ((s.N/2 : ℕ) : ℤ)) true s.parts (digits s.parts col)) * (p2 s.bits) ^ col := by
    intro r hr a ha
    rw [ha, sum_congr rfl fun i hi => by rw [hget r hr i (mem_range.1 hi)]]
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun col _ => sum_congr rfl fun i _ => by ring
  obtain ⟨a0, a1, hal⟩ := List.length_eq_two.1 hi.len
  have hl0 : a0.length = s.N + 1 := hi.rows a0 (by simp [hal])
  have hl1 : a1.length = s.N + 1 := hi.rows a1 (by simp [hal])
  have hint := lsem_interp hs hi
  rw [sum_congr rfl fun col _ => by rw [hint col]]
  subst hal
  rw [tabs_lp]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
  rw [sumZ_eq, sumZ_eq, sumZ_eq, sum_zip_mul _ _ (by simp [hl0]), sum_zip_mul _ _ (by simp [hl1]),
    e 0 (by norm_num) a0 hl0, e 1 (by norm_num) a1 hl1]
  simp only [List.sum_cons, List.sum_nil, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun col _ => ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-! ## One certificate -/

theorem residual_eq (s : Sys) (hs : SysFacts s) (hcap : ∀ x ∈ s.capTerms, x.1 < gridSize s.parts)
    (c : Cert) {den : ℕ} {al : List (List ℤ)} (hi : ISpec s.N c.sign c.k den al)
    (hwm : (walkM (tabs s).mt (tabs s).nps c.mrows).2.2 = true)
    (hwt : (walkTc (tabs s).tt (tabs s).nps c.trows).2.2 = true) :
    (c.d : ℤ) * sumZ ((al.zip (tabs s).lp).map fun x => sumZ ((x.1.zip x.2).map fun y => y.1 * y.2)) -
      (den : ℤ) * ((walkM (tabs s).mt (tabs s).nps c.mrows).1.1 -
        2 ^ s.N * (walkM (tabs s).mt (tabs s).nps c.mrows).1.2 +
        (if (s.N/2) % 2 = 0 then 1 else -1) * (walkTc (tabs s).tt (tabs s).nps c.trows).1.1 +
        (c.capMult : ℤ) * capVec s.bits s.capTerms) =
      ∑ col ∈ range (gridSize s.parts), slot s c den col * (p2 s.bits) ^ col := by
  obtain ⟨m1, _, m3⟩ := walkT_spec walkHom_fst (fun _ => true) (tabs s).mt (tabs s).nps c.mrows hwm
  obtain ⟨m1', _, _⟩ := walkT_spec walkHom_snd (fun _ => true) (tabs s).mt (tabs s).nps c.mrows hwm
  obtain ⟨t1, _, t3⟩ := walkT_spec walkHom_toZ (fun z => decide (0 ≤ z)) (tabs s).tt (tabs s).nps
    c.trows hwt
  have hM1 : (walkM (tabs s).mt (tabs s).nps c.mrows).1.1 =
      ∑ col ∈ range (gridSize s.parts), ((rowsT c.mrows).map fun y =>
        y.1 * prodParts mval s.parts y.2.reverse (digits s.parts col)).sum * (p2 s.bits) ^ col := by
    rw [← rows_pack]
    refine m1.trans (congrArg List.sum (List.map_congr_left fun y hy => ?_))
    simp only [Int.cast_id]
    rw [rowM_pack s hs.parts y.2 (m3 y hy).1]
  have hM2 : (walkM (tabs s).mt (tabs s).nps c.mrows).1.2 =
      ∑ col ∈ range (gridSize s.parts), ((rowsT c.mrows).map fun y =>
        y.1 * prodParts dval s.parts y.2.reverse (digits s.parts col)).sum * (p2 s.bits) ^ col := by
    rw [← rows_pack]
    refine m1'.trans (congrArg List.sum (List.map_congr_left fun y hy => ?_))
    simp only [Int.cast_id]
    rw [rowD_pack s hs.parts y.2 (m3 y hy).1]
  have hT1 : (walkTc (tabs s).tt (tabs s).nps c.trows).1.1 =
      ∑ col ∈ range (gridSize s.parts), ((rowsT c.trows).map fun y =>
        y.1 * (prodParts tval s.parts y.2.reverse (digits s.parts col)).re).sum * (p2 s.bits) ^ col := by
    rw [← rows_pack]
    have : (walkTc (tabs s).tt (tabs s).nps c.trows).1.1 =
        (toZ (walkTc (tabs s).tt (tabs s).nps c.trows).1).re := rfl
    rw [this]
    have t1' : toZ (walkTc (tabs s).tt (tabs s).nps c.trows).1 = _ := t1
    rw [t1']
    rw [re_list_sum]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    rw [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero,
      rowT_pack s hs.parts y.2 (t3 y hy).1]
  rw [L_pack s hs hi, hM1, hM2, hT1, capVec_eq s.bits _ s.capTerms hcap]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun col _ => ?_
  unfold slot slotM slotT caprow
  have eM : ((rowsT c.mrows).map fun y => y.1 * mrow s y.2.reverse col).sum =
      ((rowsT c.mrows).map fun y => y.1 * prodParts mval s.parts y.2.reverse (digits s.parts col)).sum -
      2 ^ s.N * ((rowsT c.mrows).map fun y =>
        y.1 * prodParts dval s.parts y.2.reverse (digits s.parts col)).sum := by
    rw [← List.sum_map_mul_left, ← list_sum_sub']
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    unfold mrow; ring
  have eT : ((rowsT c.trows).map fun y => y.1 * trow s y.2.reverse col).sum =
      (if (s.N/2) % 2 = 0 then 1 else -1) * ((rowsT c.trows).map fun y =>
        y.1 * (prodParts tval s.parts y.2.reverse (digits s.parts col)).re).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    unfold trow sgnN; ring
  rw [eM, eT]
  ring

theorem slot_bound (s : Sys) (hs : SysFacts s) (c : Cert) {den : ℕ} {al : List (List ℤ)}
    (hi : ISpec s.N c.sign c.k den al)
    (hwm : (walkM (tabs s).mt (tabs s).nps c.mrows).2.2 = true)
    (hwt : (walkTc (tabs s).tt (tabs s).nps c.trows).2.2 = true)
    (hbd : c.d * absSum al.flatten * prodN (s.parts.map total) * (s.N/2) ^ s.N +
      den * ((walkM (tabs s).mt (tabs s).nps c.mrows).2.1 * prodN (s.parts.map total) *
        (4 ^ s.N + 2 ^ s.N) +
        (walkTc (tabs s).tt (tabs s).nps c.trows).2.1 *
          prodN (s.parts.map fun p => 3 * total p * 6 ^ sumN p.dims) +
        c.capMult * absSum (s.capTerms.map Prod.snd)) < 2 ^ (s.bits - 1))
    (col : ℕ) : |slot s c den col| < 2 ^ (s.bits - 1) := by
  obtain ⟨_, m2, m3⟩ := walkT_spec walkHom_fst (fun _ => true) (tabs s).mt (tabs s).nps c.mrows hwm
  obtain ⟨_, t2, t3⟩ := walkT_spec walkHom_toZ (fun z => decide (0 ≤ z)) (tabs s).tt (tabs s).nps
    c.trows hwt
  have hL := lsem_bound hs hi col
  set cnt := prodN (s.parts.map total) with hcnt
  set tbd := prodN (s.parts.map fun p => 3 * total p * 6 ^ sumN p.dims) with htbd
  have hdl := digits_length s.parts col
  have hMb : |slotM s c.mrows col| ≤
      ((walkM (tabs s).mt (tabs s).nps c.mrows).2.1 : ℤ) * ((cnt : ℤ) * (4 ^ s.N + 2 ^ s.N)) := by
    unfold slotM
    have := abs_rows_le (rowsT c.mrows) (fun y => y.1) (fun y => mrow s y.2.reverse col)
      ((cnt : ℤ) * (4 ^ s.N + 2 ^ s.N)) (fun y hy => by
        obtain ⟨_, hl⟩ := valid_of_nps s y.2 (m3 y hy).1
        unfold mrow
        have h1 := prodParts_mval_le s.parts hs.parts y.2.reverse (digits s.parts col) hl hdl
        have h2 := prodParts_dval_le s.parts y.2.reverse (digits s.parts col) hl hdl
        rw [hs.weight] at h1
        calc _ ≤ |prodParts mval s.parts y.2.reverse (digits s.parts col)| +
              |2 ^ s.N * prodParts dval s.parts y.2.reverse (digits s.parts col)| := abs_sub _ _
          _ ≤ (cnt : ℤ) * 4 ^ s.N + 2 ^ s.N * (cnt : ℤ) := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ s.N)]
              exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = _ := by ring)
    have m2' : (walkM (tabs s).mt (tabs s).nps c.mrows).2.1 = _ := m2
    rw [m2']
    exact this
  have hTb : |slotT s c.trows col| ≤
      ((walkTc (tabs s).tt (tabs s).nps c.trows).2.1 : ℤ) * (tbd : ℤ) := by
    unfold slotT
    have := abs_rows_le (rowsT c.trows) (fun y => y.1) (fun y => trow s y.2.reverse col)
      (tbd : ℤ) (fun y hy => by
        obtain ⟨_, hl⟩ := valid_of_nps s y.2 (t3 y hy).1
        unfold trow
        have h1 := prodParts_tval_le s.parts hs.parts y.2.reverse (digits s.parts col) hl hdl
        rw [abs_mul]
        have hsg : |sgnN s.N| = 1 := by unfold sgnN; split_ifs <;> simp
        rw [hsg, one_mul]
        exact (abs_re_le_nrm _).trans h1)
    have t2' : (walkTc (tabs s).tt (tabs s).nps c.trows).2.1 = _ := t2
    rw [t2']
    exact this
  have hC := caprow_abs_le s col
  unfold slot
  have hd0 : (0 : ℤ) ≤ c.d := by positivity
  have hden0 : (0 : ℤ) ≤ den := by positivity
  have hcm0 : (0 : ℤ) ≤ c.capMult := by positivity
  calc |(c.d : ℤ) * (den * lsem s c.sign c.k col) -
        den * (slotM s c.mrows col + slotT s c.trows col + c.capMult * caprow s col)|
      ≤ |(c.d : ℤ) * (den * lsem s c.sign c.k col)| +
        |(den : ℤ) * (slotM s c.mrows col + slotT s c.trows col + c.capMult * caprow s col)| :=
        abs_sub _ _
    _ ≤ (c.d : ℤ) * ((absSum al.flatten : ℤ) * cnt * ((s.N/2 : ℕ) : ℤ) ^ s.N) +
        den * (((walkM (tabs s).mt (tabs s).nps c.mrows).2.1 : ℤ) * ((cnt : ℤ) * (4 ^ s.N + 2 ^ s.N)) +
          ((walkTc (tabs s).tt (tabs s).nps c.trows).2.1 : ℤ) * (tbd : ℤ) +
          c.capMult * (absSum (s.capTerms.map Prod.snd) : ℤ)) := by
        rw [abs_mul (c.d : ℤ), abs_mul (den : ℤ) (_ + _ + _), abs_of_nonneg hd0,
          abs_of_nonneg hden0]
        refine add_le_add (mul_le_mul_of_nonneg_left hL hd0) (mul_le_mul_of_nonneg_left ?_ hden0)
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hMb hTb)) ?_)
        rw [abs_mul, abs_of_nonneg hcm0]
        exact mul_le_mul_of_nonneg_left hC hcm0
    _ = ((c.d * absSum al.flatten * cnt * (s.N/2) ^ s.N +
          den * ((walkM (tabs s).mt (tabs s).nps c.mrows).2.1 * cnt * (4 ^ s.N + 2 ^ s.N) +
            (walkTc (tabs s).tt (tabs s).nps c.trows).2.1 * tbd +
            c.capMult * absSum (s.capTerms.map Prod.snd)) : ℕ) : ℤ) := by
        push_cast; ring
    _ < 2 ^ (s.bits - 1) := by exact_mod_cast hbd

/-! ## Soundness -/

/-- **Soundness of the checker.** -/
theorem checkSys_sound {it : ITab} {s : Sys} {cs : List Cert}
    (h : checkSys it s cs = true) (hit : itabOK s.N it = true) (x : ℕ → ℤ)
    (hx : ∀ c ∈ s.cols, 0 ≤ x c)
    (hM : ∀ js, validPos s js → (s.cols.map fun c => x c * mrow s js c).sum = 0)
    (hT : ∀ js, validPos s js → 0 ≤ (s.cols.map fun c => x c * trow s js c).sum)
    (hC : 0 ≤ (s.cols.map fun c => x c * caprow s c).sum) :
    ∀ c ∈ cs, 0 ≤ (s.cols.map fun col => x col * lsem s c.sign c.k col).sum := by
  intro c hc
  simp only [checkSys, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hsys, hcs⟩ := h
  have hcert := hcs c hc
  simp only [sysOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hsys
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hB, hN2⟩, hlen⟩, hroot⟩, hW⟩, hparts⟩, _⟩, hcolsG⟩, hcapG⟩ := hsys
  have hs : SysFacts s := ⟨hparts, hW, hroot, List.ne_nil_of_length_pos hlen, hN2⟩
  rcases hlk : lookupI c.sign c.k it with ⟨den, al⟩
  simp only [certOK, hlk, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨hd, hden⟩, hwm⟩, hwt⟩, hbd⟩, hneg⟩ := hcert
  have hi := ispec_of_itabOK hit (lookupI_mem it hlk hden)
  rw [residual_eq s hs hcapG c hi hwm hwt] at hneg
  have hslot := mask_sound s.bits (gridSize s.parts) hB (slot s c den)
    (fun col _ => slot_bound s hs c hi hwm hwt hbd col) s.cols hcolsG hneg
  have hsum : 0 ≤ (s.cols.map fun col => x col * slot s c den col).sum :=
    list_sum_nonneg' _ _ fun col hcol => mul_nonneg (hx col hcol) (hslot col hcol)
  obtain ⟨_, _, m3⟩ := walkT_spec walkHom_fst (fun _ => true) (tabs s).mt (tabs s).nps c.mrows hwm
  obtain ⟨_, _, t3⟩ := walkT_spec walkHom_toZ (fun z => decide (0 ≤ z)) (tabs s).tt (tabs s).nps
    c.trows hwt
  have eM : (s.cols.map fun col => x col * slotM s c.mrows col).sum = 0 := by
    unfold slotM
    rw [cols_rows]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    rw [hM _ (valid_of_nps s y.2 (m3 y hy).1).1, mul_zero]
  have eT : 0 ≤ (s.cols.map fun col => x col * slotT s c.trows col).sum := by
    unfold slotT
    rw [cols_rows]
    refine list_sum_nonneg' _ _ fun y hy => mul_nonneg ?_ (hT _ (valid_of_nps s y.2 (t3 y hy).1).1)
    simpa using (t3 y hy).2
  have expand : (s.cols.map fun col => x col * slot s c den col).sum =
      (c.d : ℤ) * den * (s.cols.map fun col => x col * lsem s c.sign c.k col).sum -
        den * ((s.cols.map fun col => x col * slotM s c.mrows col).sum +
          (s.cols.map fun col => x col * slotT s c.trows col).sum +
          c.capMult * (s.cols.map fun col => x col * caprow s col).sum) := by
    unfold slot
    simp only [mul_sub, mul_add, list_sum_sub', List.sum_map_add, ← List.sum_map_mul_left]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun col _ => ?_); ring
    · simp only [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun col _ => ?_); ring
  rw [expand, eM, zero_add] at hsum
  have hpos : (0 : ℤ) < (c.d : ℤ) * den := by positivity
  have hrest : 0 ≤ (den : ℤ) * ((s.cols.map fun col => x col * slotT s c.trows col).sum +
      c.capMult * (s.cols.map fun col => x col * caprow s col).sum) := by positivity
  by_contra hneg'
  have : (c.d : ℤ) * den * (s.cols.map fun col => x col * lsem s c.sign c.k col).sum < 0 :=
    mul_neg_of_pos_of_neg hpos (not_le.mp hneg')
  linarith

end Bound27.Check
