import math.SpectrumObstruction
import math.TripleInequality

/-!
# None of the ten proposed distributions in Appendix B can occur

The numbers are the even-weight coefficients in Appendix B of Kalra
and Prakash, <https://arxiv.org/abs/2501.10163v3>. The names correspond to
the equation numbers. `Realizable` quantifies over the quaternary code
itself. These exclusions leave other distributions at the same lengths open.
-/

namespace Theory.HermitianCode.Candidates

def Realizable (m : ℕ) (A : List ℕ) : Prop :=
  ∃ C : Code (Fin (2*m+1)), Isotropic C ∧ Module.finrank Letter C = m ∧ HasSpectrum C A

theorem norm_of_code {m : ℕ} {A : List ℕ} (h : Realizable m A) :
    Represented (candidateNorm m A) := by
  obtain ⟨C,hC,d,a⟩ := h
  exact necessary_norm hC (Fintype.card_fin _) d a

theorem triple_test {m : ℕ} {A : List ℕ} (h2 : A[1]?.getD 0 = 0)
    (pos : 0 < signedSum m A)
    (bad : estimate (A[3]?.getD 0 : ℕ) (A[2]?.getD 0 : ℕ) * sphereSum m 3 A <
      2 * (5 * ((A[3]?.getD 0 : ℕ) : ℤ) + 4 * (A[2]?.getD 0 : ℕ))^2 * signedSum m A) :
    ¬Realizable m A := by
  rintro ⟨C,hC,_,ha⟩
  have e := triple_inequality hC (Fintype.card_fin _) ha ((ha 1).trans h2) pos
  have f : count C 6 = A[3]?.getD 0 := ha 3
  have g : count C 4 = A[2]?.getD 0 := ha 2
  rw [f,g] at e
  exact bad.not_ge e

def b1 : List ℕ :=
  [1,0,0,36,1194,9108,53736,103404,80877,13788]

def b2 : List ℕ :=
  [1,0,0,90,1314,348,107280,434880,1282869,1543428,738072,86022]

def b3 : List ℕ :=
  [1,0,0,810,8985,13134,19728,362820,6283203,24574140,64556616,91398066,
    63125091,16705494,1387368]

def b4 : List ℕ :=
  [1,0,0,2988,45834,296382,939012,390696,478032,36246354,352884120,1382651340,
    3406283646,5132651490,4553571492,1995562656,279328743,38536398]

def b5 : List ℕ :=
  [1,0,0,0,0,0,42840,0,6715170,46236960,339481296,1334551680,3443179320,5213799360,
    4481873880,1943770752,353253285,16964640]

def b6 : List ℕ :=
  [1,0,39,1155,8679,8796,112482,487338,2805963,5398860,5548959,2268459,136485]

def b7 : List ℕ :=
  [1,0,21,759,5109,8556,61854,578946,2755767,5546652,5370165,2263167,186219]

def b8 : List ℕ :=
  [1,0,522,15045,163953,889332,2605962,3622425,3506211,24209232,130869318,
    302765415,355566699,209428092,39798054,301563]

def b9 : List ℕ :=
  [1,0,0,369,2898,4521,57951,466488,6245181,36350466,139591494,293155569,343995552,
    204720453,45717291,3433590]

def b10 : List ℕ :=
  [1,0,573,4548,10872,57435,1568526,2104353,14274369,4369902,141384465,
    311881446,382394646,166952583,30493908,18244197]

theorem exclude_b1 : ¬Realizable 9 b1 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 9 b1 = 4^7 * 18 by decide +kernel] at q
  exact dyadic_obstruction (by decide) (by decide) q

theorem exclude_b2 : ¬Realizable 11 b2 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 11 b2 = 4^8 * 486 by decide +kernel] at q
  exact dyadic_obstruction (by decide) (by decide) q

theorem exclude_b3 : ¬Realizable 14 b3 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 14 b3 = 4^12 * 162 by decide +kernel] at q
  exact dyadic_obstruction (by decide) (by decide) q

theorem exclude_b4 : ¬Realizable 17 b4 :=
  triple_test (by decide) (by decide +kernel) (by decide +kernel)

theorem exclude_b5 : ¬Realizable 17 b5 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 17 b5 = 4^13 * 3726 by decide +kernel] at q
  exact dyadic_obstruction (by decide) (by decide) q

theorem exclude_b6 : ¬Realizable 12 b6 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 12 b6 = 106168320 by decide +kernel] at q
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact inert_obstruction (p:=5) (by decide +kernel) (by decide) (by decide) q

theorem exclude_b7 : ¬Realizable 12 b7 :=
  triple_test (by decide) (by decide +kernel) (by decide +kernel)

theorem exclude_b8 : ¬Realizable 15 b8 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 15 b8 = 4^11 * 486 by decide +kernel] at q
  exact dyadic_obstruction (by decide) (by decide) q

theorem exclude_b9 : ¬Realizable 15 b9 :=
  triple_test (by decide) (by decide +kernel) (by decide +kernel)

theorem exclude_b10 : ¬Realizable 15 b10 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 15 b10 = 60133736448 by decide +kernel] at q
  let : Fact (Nat.Prime 59) := ⟨by decide⟩
  exact inert_obstruction (p:=59) (by decide +kernel) (by decide) (by decide) q

theorem appendix_exclusions :
    ¬Realizable 9 b1 ∧ ¬Realizable 11 b2 ∧ ¬Realizable 14 b3 ∧ ¬Realizable 17 b4 ∧
    ¬Realizable 17 b5 ∧ ¬Realizable 12 b6 ∧ ¬Realizable 12 b7 ∧ ¬Realizable 15 b8 ∧
    ¬Realizable 15 b9 ∧ ¬Realizable 15 b10 :=
  ⟨exclude_b1,exclude_b2,exclude_b3,exclude_b4,exclude_b5,exclude_b6,exclude_b7,
    exclude_b8,exclude_b9,exclude_b10⟩

end Theory.HermitianCode.Candidates
