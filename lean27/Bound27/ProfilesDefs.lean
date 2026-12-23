import Bound27.Standard

/-!
# Local coset profiles of the standard blocks: the computable lists

These mirror `paired`, `exceptional` and `line` in `../bound27/split_bounds.py`.
A profile lists split weights `[a, b]` (root weight, rest weight) with positive
counts, sorted lexicographically; a list of profiles keeps the order in which
Python first produces them, without repetitions.

Letters are coded `0, 1, 2, 3` for `0, 1, ω, ω²` (as in `ofNat4`), so that
addition is `xor`.
-/

namespace Bound27

/-! ## Coefficient lists -/

/-- Sum of two coefficient lists. -/
def padd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Multiply a coefficient list by `z ^ n`. -/
def shiftBy (n : ℕ) (p : List ℕ) : List ℕ := List.replicate n 0 ++ p

def sumPolys (ps : List (List ℕ)) : List ℕ := ps.foldr padd []

/-- Keep the first occurrence of every element (Python's `if col not in out`). -/
def dedupFirst {α : Type*} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

/-- The entries `([a, b], c)` of a coefficient list `c` in `b`, from `b = b₀` on. -/
def profOf (a : ℕ) : ℕ → List ℕ → Profile
  | _, [] => []
  | b, c :: cs => if c = 0 then profOf a (b+1) cs else ([a, b], c) :: profOf a (b+1) cs

/-! ## `D_{2k}`: `paired` -/

/-- Weight of a pair with entries `x` and `x + d` (coded letters). -/
def pairWt (d x : ℕ) : ℕ := (if x = 0 then 0 else 1) + (if x = d then 0 else 1)

/-- One more pair: row `s` is the weight polynomial of the first-entry sum `s`. -/
def pairStep (d : ℕ) (T : List (List ℕ)) : List (List ℕ) :=
  (List.range 4).map fun s =>
    sumPolys ((List.range 4).map fun x => shiftBy (pairWt d x) (T.getD (s ^^^ x) []))

/-- Weight polynomials of `m` pairs with common pair sum `d`, by first-entry sum. -/
def pairTable (d : ℕ) : ℕ → List (List ℕ)
  | 0 => [[1], [], [], []]
  | m+1 => pairStep d (pairTable d m)

/-- Whether the root (first entry of pair `0`) is a nonzero site. -/
def rootHit (mark : Bool) (x : ℕ) : ℕ := if mark ∧ x ≠ 0 then 1 else 0

/-- Rest-weight polynomial of the words with root weight `a`, first-entry sum `u`;
`T` is the table of the remaining pairs. -/
def rootPoly (mark : Bool) (d u a : ℕ) (T : List (List ℕ)) : List ℕ :=
  sumPolys ((List.range 4).map fun x =>
    if rootHit mark x = a then shiftBy (pairWt d x - a) (T.getD (u ^^^ x) []) else [])

/-- Profile of the coset `(d, u)` of `D_{2k}` (pair sum `d`, first-entry sum `u`). -/
def pairedProfile (k : ℕ) (mark : Bool) (d u : ℕ) : Profile :=
  let T := pairTable d (k - 1)
  profOf 0 0 (rootPoly mark d u 0 T) ++ profOf 1 0 (rootPoly mark d u 1 T)

/-- `paired(2k, mark)`. -/
def pairedProfiles (k : ℕ) (mark : Bool) : List Profile :=
  dedupFirst ([0, 1].flatMap fun d => (List.range 4).map fun u => pairedProfile k mark d u)

/-! ## `E₅`, `E₇`: `exceptional` -/

/-- `exceptional(5, mark)`: the code and the common profile of its nonzero cosets. -/
def exceptionalProfiles5 : Bool → List Profile
  | false => [[([0, 0], 1), ([0, 4], 15)], [([0, 3], 10), ([0, 5], 6)]]
  | true => [[([0, 0], 1), ([0, 4], 3), ([1, 3], 12)],
      [([0, 3], 4), ([1, 2], 6), ([1, 4], 6)]]

/-- `exceptional(7, mark)`. -/
def exceptionalProfiles7 : Bool → List Profile
  | false => [[([0, 0], 1), ([0, 4], 21), ([0, 6], 42)],
      [([0, 3], 7), ([0, 5], 42), ([0, 7], 15)]]
  | true => [[([0, 0], 1), ([0, 4], 9), ([0, 6], 6), ([1, 3], 12), ([1, 5], 36)],
      [([0, 3], 4), ([0, 5], 12), ([1, 2], 3), ([1, 4], 30), ([1, 6], 15)]]

/-! ## The line: `line` -/

/-- Lexicographic insertion of a key into a sorted tally. -/
def tallyInsert (k : List ℕ) : Profile → Profile
  | [] => [(k, 1)]
  | (k', c) :: rest =>
      if k = k' then (k', c + 1) :: rest
      else if decide (k < k') then (k, 1) :: (k', c) :: rest
      else (k', c) :: tallyInsert k rest

/-- Sorted tally of a list of keys (a normalized `Counter`). -/
def tally (ks : List (List ℕ)) : Profile := ks.foldl (fun P k => tallyInsert k P) []

/-- `combinations_with_replacement(range(n+1), r)`, in Python's order. -/
def multisets (n : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | r+1, lo => ((List.range (n + 1)).filter (lo ≤ ·)).flatMap fun x =>
      (multisets n r x).map (x :: ·)

/-- `line(n, mark)`: cosets of the line spanned by the all-one word. A multiset `h` from
`multisets` is sorted, so `sorted(set(h) - {0})` is `(dedupFirst h).filter (· ≠ 0)`. -/
def lineProfiles (n : ℕ) (mark : Bool) : List Profile :=
  dedupFirst <| ((multisets n 4 0).filter fun h =>
      h.sum = n ∧ ∀ x ∈ h, (x + h.headD 0) % 2 = 0).flatMap fun h =>
    if !mark then [tally (h.map fun x => [0, n - x])]
    else ((dedupFirst h).filter (· ≠ 0)).map fun u =>
      tally ([0, n - u] :: ((h.erase u).map fun x => [1, n - x - 1]))

end Bound27
