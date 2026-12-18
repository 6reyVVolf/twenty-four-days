# Conway’s periodic table of abundances

Review of [pull request 5](https://github.com/6reyVVolf/twenty-four-days/pull/5) at [revision 9f2752d](https://github.com/6reyVVolf/twenty-four-days/tree/9f2752d46cb398b0f07456d3b8249b6079637b70/lean)   •   Lean 4.37.0   •   [README section](https://github.com/6reyVVolf/twenty-four-days/blob/9f2752d46cb398b0f07456d3b8249b6079637b70/lean/README.md#how-much-of-each-element)

> **The definitions, scale and day counts agree with the main claim.** The gap is in rounding. The submitted inequalities permit an exact tie. A supplemental Lean proof rules out ties and confirms all fifteen corrections for every eligible input from day 304.

| Test for all 92 shares | PR guarantees | First day¹ | Failure the day before |
| --- | --- | --- | --- |
| Printed, within 1 unit | Day 278 | 259 | Rh on day 258 |
| Rounded, within ½ unit | Day 304 | 285 | Rb on day 284 |

¹ Lean checks the two failures. An exhaustive finite graph calculation in Python establishes the upper bounds at 259 and 285. Page 4 explains how the graph covers inputs of unbounded length.

### 1   What the statements actually say

**Inputs.** Day zero is the original list of natural numbers. The exclusions are exactly `[]` and `[2,2]`. A run of length 12 contributes the single count 12. The input alphabet can include zero. The two main statements give one cutting for all 92 indices together.

**Days and endpoints.** In `periodic_table`, day 278 is included and both inequalities are weak. In `rounded_table`, day 304 is included and both half-unit inequalities are weak. The two checks concern 254 and 280 further steps after day 24. The day-253 palladium failure is strict. There is no one-day shift.

**Existence and uniqueness.** `Cut` supplies the witness list in `CompoundE`. Every entry must be an element, the entries must reconstruct the word, and they must evolve independently for all iterates including zero. The reviewer’s `Cutting` agrees by definition. `unique_cutting` gives at most one cutting. Existence comes from the table theorem or `every_string`. The two `_every` results apply to any supplied cutting.

### 2   What counts as an atom

**Yes.** `occ` tests equality of whole entries. The denominator is the number of entries, each counted once regardless of its length. It is positive. An empty cutting would flatten to an empty day, and `day_eq_nil` would force an empty seed. Conway likewise counts atoms per million. These finite-day rates approximate his long-run abundances.

All 92 common words are distinct and use only 1, 2 and 3. A transuranic atom contributes to the total and to none of the 92 numerators. The generic `occ` can count one if asked. One small correction to the brief is that `¬ Dig m` admits **zero as well as values above 3**. The last two rows use 4 as a representative.

## The scale and the hydrogen reserve

### 3   One unit of the last printed place

Let T be the total number of atoms, C the count for a common species, P its printed value, R its proposed nearest value and U one unit, all three table quantities in Lean’s integer scale. Write S = 10¹⁵. Each printed abundance is a rate per million. Multiplication by 10⁹ converts it to the scale S. With d decimal places, U is 10 raised to the power 9 − d.

**PRINTED TABLE**  |S C / T − P| ≤ U

**ROUNDED TABLE**  |S C / T − R| ≤ U / 2

**Uranium** is index 0. Its printed 102.56285249 gives P = 102562852490 and U = 10. Converting the endpoints back gives 102.56285248 through 102.56285250 per million, including both. Index 2 is protactinium and index 3 is hydrogen. The index is the position in `elems`, which orders words by length.

I checked all 92 centers, units and positions against the source. Every lookup is in range, every center lies on its grid and the lower endpoints stay positive. Neither the zero fallback in `getD` nor subtraction truncated at zero changes these statements. Doubling both sides expresses half a unit exactly.

### 5   What makes the induction work

**The explanation is sound for these tables.** In `InvS`, the starting species i may be any of the 94 except hydrogen. The measured species j may be hydrogen. For lower and upper coefficients L and B the predicate requires both inequalities below.

**LOWER BOUND**  L (T + 2) ≤ S C

**UPPER BOUND**  S C + D ≤ B T

The two extra atoms belong to the lower denominator. D is a reserve in the scaled inequality, equivalent to D/S of an atom when S > 0. Its value comes from `spareH`, outside the definition. It is zero unless j is hydrogen, when it is twice the shortfall of B from S.

**For one decay row**, let h count hydrogen children and k the others. For a parent other than hydrogen, `row_ok` gives h + 2 ≤ 2k. Thus the lower reserve is at least (2k − h)L ≥ 2L. A lone hydrogen contributes a constant e to S C, equal to S for j = H and zero otherwise. The hypothesis 2e ≤ 2B + D gives kD − h(e − B) ≥ D on the upper side. These extra hypotheses of `invS_step` matter for a general table.

**For the entire day-24 cutting**, no adjacent hydrogens gives h ≤ k + 1. The exclusions force k ≥ 1, so h ≤ 2k. At this last addition we can use up the reserve. The stronger row inequality is what preserves it at each earlier induction step. Hydrogen’s own row is H → H and is handled separately.

## The fifteen corrections

**The PR alone allows a tie.** On a grid of step U, a value exactly halfway between P and R is within U/2 of both. `printed_high`, `printed_low` and `printed_right` compare constants. They give 77 equal entries, 11 printed one unit high and 4 one unit low. Together with the two bounds they put the 15 actual errors in the closed interval [½, 1] from day 304. A tie could still leave P among the nearest values.

| Element | Atomic no. | Print | Index j | Printed per million | Nearest per million |
| --- | ---: | --- | ---: | ---: | ---: |
| Pa | 91 | High | 2 | 9883.5986392 | 9883.5986391 |
| Th | 90 | High | 7 | 7581.9047125 | 7581.9047124 |
| Xe | 54 | High | 58 | 4661.8342720 | 4661.8342719 |
| Te | 52 | High | 56 | 2743.3629718 | 2743.3629717 |
| Cd | 48 | High | 45 | 950.02745646 | 950.02745645 |
| Pd | 46 | High | 68 | 559.06537946 | 559.06537945 |
| Cl | 17 | High | 17 | 25312.784218 | 25312.784217 |
| Al | 13 | High | 40 | 24573.006696 | 24573.006695 |
| Mg | 12 | High | 46 | 18850.441228 | 18850.441227 |
| Be | 4 | High | 90 | 2263.8860325 | 2263.8860324 |
| He | 2 | High | 86 | 3237.2968588 | 3237.2968587 |
| Pb | 82 | Low | 36 | 1082.8883285 | 1082.8883286 |
| Au | 79 | Low | 70 | 488.84742982 | 488.84742983 |
| Pt | 78 | Low | 78 | 375.00456738 | 375.00456739 |
| Rh | 45 | Low | 79 | 428.87015041 | 428.87015042 |

High and low compare the printed number with its unique nearest replacement. “Fifteen entries” is more precise than “fifteen digits”. For xenon a one-unit adjustment changes two characters.

### How to rule out ties

The supplement reruns the same day-280 invariant with scale 2000 S and endpoints 2000 R ± 999 U. This proves an error at most **0.4995 unit** from R for every eligible input from day 304. The grid is checked and T is positive. The theorem `fifteen_every` lists the shares outside P’s half-unit bounds in every cutting. Exactly the rows above fail.

**Why the 0.011 claim needs a date.** The script uses uranium at day 480 and compares day 540. Its smallest gap is about 0.01112136 unit for Te. Starting instead at yttrium, 1112133, Te on day 304 is only **0.01096318** unit from a midpoint. Lean verifies the strict counterexample in `near_midpoint_304`.

A separate Lean check, `LateMargins.both`, proves a gap of at least **0.01101** unit and a printed error at most **0.81990** unit from day 333 onward. These are uniform guarantees. I make no claim that day 333 is optimal.

## Why the first days are 259 and 285

### 6   What follows from the failure on day 253

**Yes, together with the upper bound.** For yttrium on day 253, `yttrium_253` puts palladium strictly below its lower bound. The error is −1.014058 units. Rhodium also fails at +1.053296. Palladium suffices for `not_on_253`. Earlier thresholds would include that failure. Day 278 works, giving the range 254–278.

Even for the first universal **single** day the conclusion holds. If all eligible inputs succeed at day d, apply that result to the input advanced by m days. It is still eligible, since only the empty word evolves to the empty word and only 22 evolves to 22. Success follows at day d + m. The supplement proves this as `shift`.

### 10   Two sharper counterexamples checked in Lean

| Input | Day | Species | Signed error in units | Allowed |
| --- | ---: | --- | ---: | ---: |
| 2212212212233312 | 258 | Rh, j = 79 | +1.002978042148 | ±1 |
| 11211322112 | 284 | Rb, j = 42 | +0.500816500867 | ±½ |

The errors are rounded here. `Boundary.lean` checks strict integer inequalities against the printed and rounded tables respectively. With the PR, the Lean results alone give **259–278** and **285–304**.

### The upper bounds use a finite graph

**Coverage.** Day one consists of count and symbol pairs. Consecutive original symbols differ, so a run contains at most one even position. Remembering parity and the last relevant values suffices to enumerate runs. Once those runs form, 4 can represent all values outside 1, 2, 3. On day two each outside value is isolated and ends a permanent piece.

**Independence.** Seven successive look-and-say operations produce day-nine blocks. The checker tests all joins through day 24 and then along the finite first-child trajectories of the decay table. A block’s last symbol never changes. This verifies that the blocks can evolve independently. Their atom counts add after 235 or 261 more days.

**All paths.** Each edge gets a signed allowance U T ± f (S C − B T), where (B, f) is (P, 1) or (R, 2). For each of the 184 inequalities per table, the checker verifies a function on vertices whose increase on each edge is at most that allowance. Its value starts at zero and ends positive. Summing cancels every interior value, proving the bound on paths of any length, including paths with repeated cycles.

Both graphs passed, with 26,224 and 174,312 edges. They share the later checks. **The upper bounds still need formalization in Lean.** See `Proof.md` for the mathematical argument and `verify.py` for the exact calculations.

## What Conway printed

### 7   Two printings agree on all 92 abundances

I could not open the original scan of **Eureka 46 (1986)**. Two other printings of J. H. Conway’s “The Weird and Wonderful Chemistry of Audioactive Decay” confirm every entry of `TABLE`, including the fifteen on page 3 and their trailing zeros.

**[Springer reprint, 1987](https://sites.math.rutgers.edu/~zeilberg/EM12/ConwayWW.pdf#page=5).** I read the scanned table on pp. 177–178 of T. M. Cover and B. Gopinath, eds., Open Problems in Communication and Computation. See also pp. 176 and 184 for the definition and the Arithmetical Theorem.

**[Eureka 65, p. 18](https://tomrocksmaths.com/wp-content/uploads/2019/07/eureka_65.pdf#page=18).** I checked atomic numbers, symbols and decimal text against the typeset table. It gives atoms per million. The Arithmetical Theorem on p. 21 concerns positive limits for the common elements in eligible common strings.

**Neon and nickel.** Both printings give Ne 11109.006821 and Ni 13871.124200. [MathWorld](https://mathworld.wolfram.com/CosmologicalTheorem.html) gives 11109.006696 and 13871.123200, matching the variants in the brief. Those are lower by 125 and 1,000 last-place units. Neither element belongs among the fifteen. I did not inspect the specific archived Wikipedia copy.

**Uranium and strontium.** Both entries read 102.56285249. The table assigns 3 to U and 3112112 to Sr. Only yttrium produces either, one of each. This explains their equal abundances. The number alone could not identify the two strings.

### A separate discrepancy in the string column

In Eureka 65 each row below U shows the decay of the next higher element, with the current atom spelled out. Reconstructing it from the verified words gives four differences. These findings apply to this reprint alone.

| Row | Eureka 65, p. 18 | From the look-and-say rule |
| --- | --- | --- |
| 72  Hf | 11132.Pa.H.Ce.W | 11132.Pa.H.Ca.W |
| 64  Gd | Ho.1321133112 | Ho.13221133112 |
| 34  Se | 13111321222113222112 | 13211321222113222112 |
| 31  Ga | Ho.13221133122211331 | Ho.13221133122211332 |

### 8   Prior work and the limits of the search

Searches for exact corrected values, errata and look-and-say work in Lean, Coq and Isabelle found no earlier notice of these fifteen corrections or proof-assistant verification of the abundances. Priority remains open.

The closest precedent is R. A. Litherland’s [The Audioactive Package, §§5–6](https://oeis.org/A005150/a005150_4.pdf#page=5). The [notebook source](https://oeis.org/A005150/a005150.tar.gz) computes the abundances at high precision and displays eleven figures. I found no comparison to the printed column there. [Lairez and Storozhenko](https://arxiv.org/abs/2409.20341) use automata for the cosmological theorem, a different result.

## What I would change and prove next

### 9   Edits to the README at the reviewed revision

**[Lines 209, 249–257](https://github.com/6reyVVolf/twenty-four-days/blob/9f2752d46cb398b0f07456d3b8249b6079637b70/lean/README.md#L209-L257).** Keep both input exclusions and restrict positivity to the 92 common limits. The PR leaves convergence open. My suggested wording for the PR alone is below.

> From day 304 each proposed value is a nearest grid point at the printed precision, with ties allowed. In fifteen rows the printed value differs from it by one unit. In those rows the share is at least half a unit from the printed value.

The supplement justifies “fifteen printed entries differ from the unique nearest values”. Update the comments generated by [eureka.py](https://github.com/6reyVVolf/twenty-four-days/blob/9f2752d46cb398b0f07456d3b8249b6079637b70/lean/tools/eureka.py#L292). Its 0.011 and 0.82 figures concern uranium at day 480. Agreement with day 540 cannot bound the limiting error.

**Rank and rates.** `commonest_rarest` gives weak rankings among the 92. `hydrogen_and_arsenic` bounds the rates for the whole cutting at 91,790–91,791 and 27–28 per million respectively. Individual million-atom blocks have no such guarantee.

**[Lines 263–265](https://github.com/6reyVVolf/twenty-four-days/blob/9f2752d46cb398b0f07456d3b8249b6079637b70/lean/README.md#L263-L265).** Say “at most one cutting” until existence is established. The script finds the first successful invariant checks at 254 and 280. Saying “nothing” follows about rarity goes too far. Summing the common lower bounds limits the total transuranic share.

| From day | Maximum implied fraction | Lean supplement |
| --- | --- | --- |
| 278 | 32,572 / 10¹⁵ | other_printed |
| 304 | 36,509 / (2 × 10¹⁵) | other_rounded |

**[Lines 301–307](https://github.com/6reyVVolf/twenty-four-days/blob/9f2752d46cb398b0f07456d3b8249b6079637b70/lean/README.md#L301-L307).** Exclude H → H from the row argument. Both final groups contain four, so say “up to eight”. In the script’s summary of check 5, qualify “never” as “on none of days 0–599”.

### 10   A common limit and the next formal target

The supplement proves `share_limit_every`. For any common j and k > 0, one rational interval [a/b, a/b + 1/k] works for all eligible seeds and cuttings on every sufficiently late day. Every non-hydrogen species has a path of 16 steps to holmium. That shared descendant allows the interval to shrink by a fixed factor. No abundance value enters this proof.

For the seed 3 the resulting sequence of shares is Cauchy, so completeness gives a real limit. Each closed interval contains that limit. All eligible inputs eventually lie in the same interval of arbitrarily small width, giving uniform convergence. The printed lower bounds give positivity and the uniform margin preserves unique rounding in the limit. Lean proves the integer interval criterion. I would next formalize the graph proof on page 4, then identify the limiting vector as the normalized eigenvector of the decay matrix.

**Verification.** All 75 build jobs, both review files, the PR script, six new Lean modules with replay and both graphs passed. I found no proof placeholders or custom axioms in the reviewed Lean additions. Axiom reports show only `propext`, `Classical.choice` and `Quot.sound`.

