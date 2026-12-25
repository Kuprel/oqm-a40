import Bound27.Final
import Bound27.Qubit.FiveQubit

/-! Run with `lake env lean Audit.lean` after building `Bound27.Final` and
`Bound27.Qubit.FiveQubit` (see README). -/

-- The code part: every Hermitian self-dual code over 𝔽₄ of length ≤ 28.
#check @Bound27.bound
#print axioms Bound27.bound

-- The qubit statement: one-output M₃ codes with at most 27 inputs.
#check @Bound27.Qubit.m3_bound
#print axioms Bound27.Qubit.m3_bound

-- Its hypotheses can be met, and the bound is attained (the trivial one-qubit code).
#check @Bound27.Qubit.trivial_example
#print axioms Bound27.Qubit.trivial_example

-- A three-qubit example: the singlet code with an entangling Clifford decoder meets every
-- hypothesis, and its output Bloch coordinates are exactly t.
#check @Bound27.Qubit.singlet_example
#print axioms Bound27.Qubit.singlet_example

-- The five-qubit code attains the bound: |r| = |t| at the threshold 7t² = 1.
#check @Bound27.Qubit.five_qubit_example
#print axioms Bound27.Qubit.five_qubit_example
