/-
Finite facts about the standard genetic code (NCBI translation table 1),
checked by the Lean kernel by plain evaluation.

Codons are numbered 0..63 in NCBI order: first base slowest, bases in the
order T, C, A, G (so TTT = 0, TTC = 1, TTA = 2, TTG = 3, TCT = 4, ...,
GGG = 63). Meanings are numbered by position in "ACDEFGHIKLMNPQRSTVWY*",
so A = 0, ..., Y = 19, stop = 20.

`check_lean_tables.py` in this folder rebuilds the two lists below from the
pinned NCBI file and compares them with this file character for character.

Written by an AI agent. Not reviewed by a person.
-/

namespace Bi0.Code

/-- NCBI table 1, "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG". -/
def std : List Nat :=
  [4, 4, 9, 9, 15, 15, 15, 15, 19, 19, 20, 20, 1, 1, 20, 18,
   9, 9, 9, 9, 12, 12, 12, 12, 6, 6, 13, 13, 14, 14, 14, 14,
   7, 7, 7, 10, 16, 16, 16, 16, 11, 11, 8, 8, 15, 15, 14, 14,
   17, 17, 17, 17, 0, 0, 0, 0, 2, 2, 3, 3, 5, 5, 5, 5]

/-- The 24 orderings of the four bases. -/
def perms : List (List Nat) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
   [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

/-- Meaning of codon `i` under a code given as a list. -/
def aa (code : List Nat) (i : Nat) : Nat := code.getD i 99

/-- A box is the four codons that share their first two bases; boxes are
numbered 0..15. A box is four-fold when its four codons mean the same. -/
def fourfold (code : List Nat) (b : Nat) : Bool :=
  aa code (4 * b) == aa code (4 * b + 1) && aa code (4 * b) == aa code (4 * b + 2)
    && aa code (4 * b) == aa code (4 * b + 3)

theorem std_length : std.length = 64 := by decide

/-- Exactly 8 of the 16 boxes are four-fold. -/
theorem fourfold_count : ((List.range 16).filter (fourfold std)).length = 8 := by decide

/-- **Rumer's exchange.** Swapping T with G and C with A in the first two
positions sends base number `x` to `3 - x`, so it sends box `b` to box
`15 - b`. It turns every four-fold box into a box that is not four-fold, and
back. -/
theorem rumer_exchange : ∀ b, b < 16 → fourfold std (15 - b) = !fourfold std b := by decide

/-- Relabel the first base by `p1` and the second by `p2`. -/
def act (p1 p2 : List Nat) (b : Nat) : Nat := 4 * p1.getD (b / 4) 0 + p2.getD (b % 4) 0

/-- Does the relabelling exchange the four-fold boxes with the others? -/
def exchanges (p1 p2 : List Nat) : Bool :=
  (List.range 16).all (fun b => fourfold std (act p1 p2 b) == !fourfold std b)

/-- Of the 576 relabellings of the first two positions, exactly 8 exchange
the four-fold boxes with the others. -/
theorem rumer_count :
    (perms.map (fun p1 => (perms.filter (exchanges p1)).length)).sum = 8 := by decide +kernel

/-- Exactly one of them uses the same relabelling at both positions, and it
is `[3, 2, 1, 0]`: T with G, C with A. -/
theorem rumer_same_at_both : perms.filter (fun p => exchanges p p) = [[3, 2, 1, 0]] := by
  decide +kernel

/-- In every box, the codons ending in T and in C mean the same. -/
theorem third_base_T_C : ∀ b, b < 16 → aa std (4 * b) = aa std (4 * b + 1) := by decide

/-- Exactly two boxes tell A from G in the third position
(ATA/ATG: Ile/Met, and TGA/TGG: stop/Trp). -/
theorem third_base_A_G :
    (List.range 16).filter (fun b => aa std (4 * b + 2) != aa std (4 * b + 3)) = [3, 8] := by
  decide

/-! ## The codon chain is not a chain on amino acids -/

/-- The nine codons one base change away from codon `i`. -/
def nbrs (i : Nat) : List Nat :=
  ((List.range 4).filter (fun x => x != i / 16)).map (fun x => 16 * x + i % 16)
    ++ ((List.range 4).filter (fun y => y != (i / 4) % 4)).map (fun y => 16 * (i / 16) + 4 * y + i % 4)
    ++ ((List.range 4).filter (fun z => z != i % 4)).map (fun z => 4 * (i / 4) + z)

/-- How many of the nine neighbours of codon `i` have meaning `t`. -/
def into (code : List Nat) (i t : Nat) : Nat := ((nbrs i).filter (fun j => aa code j == t)).length

/-- Kemeny-Snell condition for the walk that picks one of the nine
neighbours uniformly: codons with the same meaning must have the same
number of neighbours of each meaning. -/
def lumpable (code : List Nat) : Bool :=
  (List.range 64).all (fun i => (List.range 64).all (fun j =>
    aa code i != aa code j || (List.range 21).all (fun t => into code i t == into code j t)))

theorem nbrs_count : ∀ i, i < 64 → (nbrs i).length = 9 := by decide +kernel

/-- A witness: TTA (codon 2) and CTT (codon 16) both mean Leu (9), but TTA
has two Phe (4) neighbours (TTT, TTC) and CTT has one (TTT). -/
theorem std_witness : aa std 2 = aa std 16 ∧ into std 2 4 = 2 ∧ into std 16 4 = 1 := by decide

/-- So the standard code is not exactly lumpable. -/
theorem std_not_lumpable : lumpable std = false := by decide +kernel

/-- Control that must pass: a code whose meaning is just the first base is
exactly lumpable, so the test above can say yes. -/
theorem first_base_code_lumpable : lumpable ((List.range 64).map (fun i => i / 16)) = true := by
  decide +kernel

end Bi0.Code
