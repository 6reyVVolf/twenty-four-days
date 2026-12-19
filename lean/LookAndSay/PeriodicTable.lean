/-
PeriodicTable.lean: Conway's table of abundances, as he printed it, for every string.

J. H. Conway's paper of 1986 has a Periodic Table (Eureka 46, pages 8 and 9) that gives,
for each of the 92 common elements, its abundance: how many of every million atoms are
of that element, in the long run. Each is printed to eleven figures. This file holds the
92 printed numbers and proves that they are right to within one unit of the last printed
place, for every string but the empty one and 22, from day 278 on (`periodic_table`).
Fifteen of them are one unit of the last place away from the share rounded: the file
also holds the 92 shares rounded afresh to the same places, and proves those right to
within half a unit, both ends included, from day 304 on (`rounded_table`).

Reviewers' files outside this library go further. They have the bounds with "less
than", so that the fifteen are not the nearest; the first days on which the two tables
hold for every string, 259 and 285; and a limit for each share. See the folders
`EarliestDays` and `PeriodicTableChecks`.

The printed numbers were read off the scan in the Archimedeans' Eureka Digital Archive.
The script `tools/eureka.py` holds them by atomic number, says how they were read, works
out the rounded ones from the decay table, and writes this file. The proofs are checks
by Lean's kernel on day 254 and on day 280 of the decay table, for each element
(`chunk_0`, `half_0` and the rest), and `shares_of_table`.

This file is written by `python3 tools/eureka.py --lean LookAndSay`. Change the script,
not this file.
-/
import LookAndSay.Shares

namespace LookAndSay

/-- The abundances as printed, times 10⁹, in the order of `elems`: entry `j` is the
number of atoms of species `j` in every 10¹⁵. Each line names the element by Conway's
atomic number and symbol. -/
def printedL : List Nat := [
  102562852490,  -- 92 U
  56072543129000,  -- 20 Ca
  9883598639200,  -- 91 Pa
  91790383216000,  -- 1 H
  29820456167000,  -- 61 Pm
  23571391336000,  -- 30 Zn
  43014360913000,  -- 19 K
  7581904712500,  -- 90 Th
  32997170122000,  -- 18 Ar
  6926935204500,  -- 89 Ac
  10326833312000,  -- 57 La
  2669097036300,  -- 72 Hf
  1614394668700,  -- 50 Sn
  20605882611000,  -- 24 Cr
  45645877256000,  -- 27 Co
  22875863883000,  -- 60 Nd
  18082082203000,  -- 29 Cu
  25312784218000,  -- 17 Cl
  5313789499900,  -- 88 Ra
  7921918828400,  -- 56 Ba
  2047517320000,  -- 71 Lu
  15408115182000,  -- 62 Sm
  133698603150,  -- 39 Y
  20085668709000,  -- 63 Eu
  47987529438000,  -- 67 Ho
  32032812960000,  -- 14 Si
  2398799831100,  -- 85 At
  102562852490,  -- 38 Sr
  2104488193300,  -- 51 Sb
  1238434197200,  -- 49 In
  13871124200000,  -- 28 Ni
  35015858546000,  -- 26 Fe
  15807181592000,  -- 23 V
  6077061188900,  -- 55 Cs
  17548529287000,  -- 59 Pr
  14481448773000,  -- 11 Na
  1082888328500,  -- 82 Pb
  1098595599700,  -- 68 Er
  19417939250000,  -- 16 S
  4076313407800,  -- 87 Fr
  24573006696000,  -- 13 Al
  1840166968300,  -- 84 Po
  78678000089,  -- 37 Rb
  1570691180800,  -- 70 Yb
  13461825166000,  -- 58 Ce
  950027456460,  -- 48 Cd
  18850441228000,  -- 12 Mg
  1411628610000,  -- 83 Bi
  21662972821000,  -- 64 Gd
  11109006821000,  -- 10 Ne
  830705132930,  -- 81 Tl
  26861360180000,  -- 25 Mn
  36812186418000,  -- 66 Dy
  728784920560,  -- 47 Ag
  14895886658000,  -- 15 P
  3127020932800,  -- 86 Rn
  2743362971800,  -- 52 Te
  12126002783000,  -- 22 Ti
  4661834272000,  -- 54 Xe
  1204908384100,  -- 69 Tm
  60355455682,  -- 36 Kr
  8521939653900,  -- 9 F
  637250397550,  -- 80 Hg
  386077049430,  -- 43 Tc
  46299868152,  -- 35 Br
  28239358949000,  -- 65 Tb
  9302097444300,  -- 21 Sc
  1447890564200,  -- 31 Ga
  559065379460,  -- 46 Pd
  6537349075000,  -- 8 O
  488847429820,  -- 79 Au
  3576185610700,  -- 53 I
  35517547944,  -- 34 Se
  296167368520,  -- 42 Mo
  328994805760,  -- 44 Ru
  174286459970,  -- 40 Zr
  1887437227600,  -- 32 Ge
  5014930246400,  -- 7 N
  375004567380,  -- 78 Pt
  428870150410,  -- 45 Rh
  27246216076,  -- 33 As
  4220066598200,  -- 3 Li
  315566552520,  -- 74 W
  227195867520,  -- 41 Nb
  3847052541900,  -- 6 C
  287673447750,  -- 77 Ir
  3237296858800,  -- 2 He
  242077366660,  -- 73 Ta
  2951150371600,  -- 5 B
  220680012290,  -- 76 Os
  2263886032500,  -- 4 Be
  169288018080  -- 75 Re
]

/-- One unit of the last printed place of each, times 10⁹. -/
def ulpL : List Nat := [
  10, 1000, 100, 1000, 1000, 1000, 1000, 100,
  1000, 100, 1000, 100, 100, 1000, 1000, 1000,
  1000, 1000, 100, 100, 100, 1000, 10, 1000,
  1000, 1000, 100, 10, 100, 100, 1000, 1000,
  1000, 100, 1000, 1000, 100, 100, 1000, 100,
  1000, 100, 1, 100, 1000, 10, 1000, 100,
  1000, 1000, 10, 1000, 1000, 10, 1000, 100,
  100, 1000, 100, 100, 1, 100, 10, 10,
  1, 1000, 100, 100, 10, 100, 10, 100,
  1, 10, 10, 10, 100, 100, 10, 10,
  1, 100, 10, 10, 100, 10, 100, 10,
  100, 10, 100, 10
]

def printed (j : Nat) : Nat := printedL.getD j 0
def ulp (j : Nat) : Nat := ulpL.getD j 0

/-! ### The table as printed -/

/-- The check for the species from `a` on, `k` of them, on day 254: the lower bound is
the printed number less one unit of its last place, and the upper bound the printed
number and one unit. -/
noncomputable def chunkB (a k : Nat) : Bool :=
  (List.range' a k).all (fun j =>
    invSB j (printed j - ulp j) (printed j + ulp j) (10 ^ 15)
      (spareH (10 ^ 15) (printed 3 + ulp 3) j) 254)

theorem of_chunk {a k j : Nat} (h : chunkB a k = true) (h1 : a ≤ j) (h2 : j < a + k) :
    InvS j (printed j - ulp j) (printed j + ulp j) (10 ^ 15)
      (spareH (10 ^ 15) (printed 3 + ulp 3) j) 254 :=
  invS_of_check (List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1, h2⟩))

theorem chunk_0 : chunkB 0 8 = true := by decide +kernel
theorem chunk_8 : chunkB 8 8 = true := by decide +kernel
theorem chunk_16 : chunkB 16 8 = true := by decide +kernel
theorem chunk_24 : chunkB 24 8 = true := by decide +kernel
theorem chunk_32 : chunkB 32 8 = true := by decide +kernel
theorem chunk_40 : chunkB 40 8 = true := by decide +kernel
theorem chunk_48 : chunkB 48 8 = true := by decide +kernel
theorem chunk_56 : chunkB 56 8 = true := by decide +kernel
theorem chunk_64 : chunkB 64 8 = true := by decide +kernel
theorem chunk_72 : chunkB 72 8 = true := by decide +kernel
theorem chunk_80 : chunkB 80 8 = true := by decide +kernel
theorem chunk_88 : chunkB 88 4 = true := by decide +kernel

/-- On day 254 the invariant holds for each of the 92. -/
theorem table_inv {j : Nat} (hj : j < 92) :
    InvS j (printed j - ulp j) (printed j + ulp j) (10 ^ 15)
      (spareH (10 ^ 15) (printed 3 + ulp 3) j) 254 := by
  by_cases h0 : j < 8
  · exact of_chunk chunk_0 (by omega) (by omega)
  by_cases h8 : j < 16
  · exact of_chunk chunk_8 (by omega) (by omega)
  by_cases h16 : j < 24
  · exact of_chunk chunk_16 (by omega) (by omega)
  by_cases h24 : j < 32
  · exact of_chunk chunk_24 (by omega) (by omega)
  by_cases h32 : j < 40
  · exact of_chunk chunk_32 (by omega) (by omega)
  by_cases h40 : j < 48
  · exact of_chunk chunk_40 (by omega) (by omega)
  by_cases h48 : j < 56
  · exact of_chunk chunk_48 (by omega) (by omega)
  by_cases h56 : j < 64
  · exact of_chunk chunk_56 (by omega) (by omega)
  by_cases h64 : j < 72
  · exact of_chunk chunk_64 (by omega) (by omega)
  by_cases h72 : j < 80
  · exact of_chunk chunk_72 (by omega) (by omega)
  by_cases h80 : j < 88
  · exact of_chunk chunk_80 (by omega) (by omega)
  exact of_chunk chunk_88 (by omega) (by omega)

/-- **Conway's Periodic Table, as printed.** Take any finite string of natural numbers
but the empty one and 22, and any day `n` from 278 on (day 0 is the string itself). On
that day the string has a cutting into elements, in the sense of `every_string`, in which
each of the 92 common elements has the share of the atoms that Conway printed for it in
1986, to within one unit of the last printed place: where `printed j` atoms in 10¹⁵ are
printed for species `j`, and `ulp j` is the unit, its atoms are at least `printed j - ulp j`
and at most `printed j + ulp j` in every 10¹⁵ of the cutting's atoms. Transuranic atoms
are counted among the atoms, and are none of the 92. It is one cutting for all 92. -/
theorem periodic_table (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
      10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length :=
  shares_of_table 254 (10 ^ 15) (fun j => printed j - ulp j) (fun j => printed j + ulp j)
    (fun _ hj => table_inv hj) u hu h22 n hn

/-! ### Hydrogen the commonest, arsenic the rarest -/

/-- Arsenic. -/
def arsenic : List Nat := [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 2]

theorem species_80 : species 80 = arsenic := by decide +kernel

/-- Every other element's upper bound is at most hydrogen's lower bound, and its lower
bound is at least arsenic's upper bound. -/
theorem bounds_ordered : (List.range 92).all (fun j =>
    (j == 3 || Nat.ble (printed j + ulp j) (printed 3 - ulp 3)) &&
    (j == 80 || Nat.ble (printed 80 + ulp 80) (printed j - ulp j))) = true := by
  decide +kernel

/-- **The commonest and the rarest.** From day 278 on, in every string but the empty one
and 22, cut into elements: none of the 92 has more atoms than hydrogen, and none of the
92 has fewer than arsenic. -/
theorem commonest_rarest (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      occ (species j) es ≤ occ [2,2] es ∧ occ arsenic es ≤ occ (species j) es := by
  obtain ⟨es, hc, H⟩ := periodic_table u hu h22 n hn
  refine ⟨es, hc, fun j hj => ?_⟩
  have Hj := H j hj
  have H3 := H 3 (by decide)
  have H80 := H 80 (by decide)
  rw [species_3] at H3
  rw [species_80] at H80
  have B := List.all_eq_true.mp bounds_ordered j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at B
  have pos : 0 < 10 ^ 15 := by decide
  constructor
  · rcases B.1 with h | h
    · subst h; rw [species_3]; exact Nat.le_refl _
    · have m := Nat.mul_le_mul_right es.length h
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans Hj.2 (Nat.le_trans m H3.1)) pos
  · rcases B.2 with h | h
    · subst h; rw [species_80]; exact Nat.le_refl _
    · have m := Nat.mul_le_mul_right es.length h
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans H80.2 (Nat.le_trans m Hj.1)) pos

/-- **Conway's sentence.** His page 7 says that of every million atoms about 91790 will
be of hydrogen and about 27 of arsenic. From day 278 on, in every string but the empty
one and 22, cut into elements: hydrogen is at least 91790 and at most 91791 in a million
of all the cutting's atoms, and arsenic at least 27 and at most 28 in a million. These
are rates for the whole cutting, not counts for each stretch of a million atoms. -/
theorem hydrogen_and_arsenic (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧
      91790 * es.length ≤ 1000000 * occ [2,2] es ∧ 1000000 * occ [2,2] es ≤ 91791 * es.length ∧
      27 * es.length ≤ 1000000 * occ arsenic es ∧ 1000000 * occ arsenic es ≤ 28 * es.length := by
  obtain ⟨es, hc, H⟩ := periodic_table u hu h22 n hn
  have H3 := H 3 (by decide)
  have H80 := H 80 (by decide)
  rw [species_3] at H3
  rw [species_80] at H80
  have e1 : printed 3 - ulp 3 = 91790383215000 := by decide +kernel
  have e2 : printed 3 + ulp 3 = 91790383217000 := by decide +kernel
  have e3 : printed 80 - ulp 80 = 27246216075 := by decide +kernel
  have e4 : printed 80 + ulp 80 = 27246216077 := by decide +kernel
  have e5 : (10 : Nat) ^ 15 = 1000000000000000 := by decide
  rw [e1, e2, e5] at H3
  rw [e3, e4, e5] at H80
  refine ⟨es, hc, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The table rounded afresh -/

/-- The shares rounded to the places that the paper prints, times 10⁹, in the order of
`elems`. `tools/eureka.py` works them out from the decay table. Here they are only
numbers; `rounded_table` is what says that they are right. -/
def roundedL : List Nat := [
  102562852490,  -- 92 U
  56072543129000,  -- 20 Ca
  9883598639100,  -- 91 Pa
  91790383216000,  -- 1 H
  29820456167000,  -- 61 Pm
  23571391336000,  -- 30 Zn
  43014360913000,  -- 19 K
  7581904712400,  -- 90 Th
  32997170122000,  -- 18 Ar
  6926935204500,  -- 89 Ac
  10326833312000,  -- 57 La
  2669097036300,  -- 72 Hf
  1614394668700,  -- 50 Sn
  20605882611000,  -- 24 Cr
  45645877256000,  -- 27 Co
  22875863883000,  -- 60 Nd
  18082082203000,  -- 29 Cu
  25312784217000,  -- 17 Cl
  5313789499900,  -- 88 Ra
  7921918828400,  -- 56 Ba
  2047517320000,  -- 71 Lu
  15408115182000,  -- 62 Sm
  133698603150,  -- 39 Y
  20085668709000,  -- 63 Eu
  47987529438000,  -- 67 Ho
  32032812960000,  -- 14 Si
  2398799831100,  -- 85 At
  102562852490,  -- 38 Sr
  2104488193300,  -- 51 Sb
  1238434197200,  -- 49 In
  13871124200000,  -- 28 Ni
  35015858546000,  -- 26 Fe
  15807181592000,  -- 23 V
  6077061188900,  -- 55 Cs
  17548529287000,  -- 59 Pr
  14481448773000,  -- 11 Na
  1082888328600,  -- 82 Pb
  1098595599700,  -- 68 Er
  19417939250000,  -- 16 S
  4076313407800,  -- 87 Fr
  24573006695000,  -- 13 Al
  1840166968300,  -- 84 Po
  78678000089,  -- 37 Rb
  1570691180800,  -- 70 Yb
  13461825166000,  -- 58 Ce
  950027456450,  -- 48 Cd
  18850441227000,  -- 12 Mg
  1411628610000,  -- 83 Bi
  21662972821000,  -- 64 Gd
  11109006821000,  -- 10 Ne
  830705132930,  -- 81 Tl
  26861360180000,  -- 25 Mn
  36812186418000,  -- 66 Dy
  728784920560,  -- 47 Ag
  14895886658000,  -- 15 P
  3127020932800,  -- 86 Rn
  2743362971700,  -- 52 Te
  12126002783000,  -- 22 Ti
  4661834271900,  -- 54 Xe
  1204908384100,  -- 69 Tm
  60355455682,  -- 36 Kr
  8521939653900,  -- 9 F
  637250397550,  -- 80 Hg
  386077049430,  -- 43 Tc
  46299868152,  -- 35 Br
  28239358949000,  -- 65 Tb
  9302097444300,  -- 21 Sc
  1447890564200,  -- 31 Ga
  559065379450,  -- 46 Pd
  6537349075000,  -- 8 O
  488847429830,  -- 79 Au
  3576185610700,  -- 53 I
  35517547944,  -- 34 Se
  296167368520,  -- 42 Mo
  328994805760,  -- 44 Ru
  174286459970,  -- 40 Zr
  1887437227600,  -- 32 Ge
  5014930246400,  -- 7 N
  375004567390,  -- 78 Pt
  428870150420,  -- 45 Rh
  27246216076,  -- 33 As
  4220066598200,  -- 3 Li
  315566552520,  -- 74 W
  227195867520,  -- 41 Nb
  3847052541900,  -- 6 C
  287673447750,  -- 77 Ir
  3237296858700,  -- 2 He
  242077366660,  -- 73 Ta
  2951150371600,  -- 5 B
  220680012290,  -- 76 Os
  2263886032400,  -- 4 Be
  169288018080  -- 75 Re
]

def rounded (j : Nat) : Nat := roundedL.getD j 0

/-- The check for the species from `a` on, `k` of them, on day 280, in halves of 10¹⁵:
the bounds are the rounded number less half a unit of its last place, and the rounded
number and half a unit. -/
noncomputable def halfB (a k : Nat) : Bool :=
  (List.range' a k).all (fun j =>
    invSB j (2 * rounded j - ulp j) (2 * rounded j + ulp j) (2 * 10 ^ 15)
      (spareH (2 * 10 ^ 15) (2 * rounded 3 + ulp 3) j) 280)

theorem of_half {a k j : Nat} (h : halfB a k = true) (h1 : a ≤ j) (h2 : j < a + k) :
    InvS j (2 * rounded j - ulp j) (2 * rounded j + ulp j) (2 * 10 ^ 15)
      (spareH (2 * 10 ^ 15) (2 * rounded 3 + ulp 3) j) 280 :=
  invS_of_check (List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1, h2⟩))

theorem half_0 : halfB 0 8 = true := by decide +kernel
theorem half_8 : halfB 8 8 = true := by decide +kernel
theorem half_16 : halfB 16 8 = true := by decide +kernel
theorem half_24 : halfB 24 8 = true := by decide +kernel
theorem half_32 : halfB 32 8 = true := by decide +kernel
theorem half_40 : halfB 40 8 = true := by decide +kernel
theorem half_48 : halfB 48 8 = true := by decide +kernel
theorem half_56 : halfB 56 8 = true := by decide +kernel
theorem half_64 : halfB 64 8 = true := by decide +kernel
theorem half_72 : halfB 72 8 = true := by decide +kernel
theorem half_80 : halfB 80 8 = true := by decide +kernel
theorem half_88 : halfB 88 4 = true := by decide +kernel

/-- On day 280 the invariant holds for each of the 92, with half a unit. -/
theorem rounded_inv {j : Nat} (hj : j < 92) :
    InvS j (2 * rounded j - ulp j) (2 * rounded j + ulp j) (2 * 10 ^ 15)
      (spareH (2 * 10 ^ 15) (2 * rounded 3 + ulp 3) j) 280 := by
  by_cases h0 : j < 8
  · exact of_half half_0 (by omega) (by omega)
  by_cases h8 : j < 16
  · exact of_half half_8 (by omega) (by omega)
  by_cases h16 : j < 24
  · exact of_half half_16 (by omega) (by omega)
  by_cases h24 : j < 32
  · exact of_half half_24 (by omega) (by omega)
  by_cases h32 : j < 40
  · exact of_half half_32 (by omega) (by omega)
  by_cases h40 : j < 48
  · exact of_half half_40 (by omega) (by omega)
  by_cases h48 : j < 56
  · exact of_half half_48 (by omega) (by omega)
  by_cases h56 : j < 64
  · exact of_half half_56 (by omega) (by omega)
  by_cases h64 : j < 72
  · exact of_half half_64 (by omega) (by omega)
  by_cases h72 : j < 80
  · exact of_half half_72 (by omega) (by omega)
  by_cases h80 : j < 88
  · exact of_half half_80 (by omega) (by omega)
  exact of_half half_88 (by omega) (by omega)

/-- **The table, rounded afresh.** Take any finite string of natural numbers but the
empty one and 22, and any day `n` from 304 on. On that day the string has a cutting into
elements in which each of the 92 common elements has a share of the atoms that is within
half a unit of the last printed place of `rounded j` atoms in 10¹⁵, both ends included.
So on each of those days `rounded j` is a nearest number of that place to the day's
share. The bounds include both ends, so a share exactly between two neighbours is not
ruled out here. It is one cutting for all 92. -/
theorem rounded_table (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 304 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
      2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length :=
  shares_of_table 280 (2 * 10 ^ 15) (fun j => 2 * rounded j - ulp j)
    (fun j => 2 * rounded j + ulp j) (fun _ hj => rounded_inv hj) u hu h22 n hn

/-- The eleven species whose printed abundance is one unit of its last place above the
rounded one: Pa, Th, Cl, Al, Cd, Mg, Te, Xe, Pd, He, Be. -/
theorem printed_high : (List.range 92).filter (fun j => Nat.beq (rounded j + ulp j) (printed j))
    = [2, 7, 17, 40, 45, 46, 56, 58, 68, 86, 90] := by decide +kernel

/-- The four whose printed abundance is one unit below the rounded one:
Pb, Au, Pt, Rh. -/
theorem printed_low : (List.range 92).filter (fun j => Nat.beq (rounded j) (printed j + ulp j))
    = [36, 70, 78, 79] := by decide +kernel

/-- For the other 77 the printed abundance is the rounded one. -/
theorem printed_right :
    ((List.range 92).filter (fun j => Nat.beq (rounded j) (printed j))).length = 77 := by
  decide +kernel

end LookAndSay
