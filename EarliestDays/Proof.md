# Why days 259 and 285 are exact

The earlier verification separated a finite calculation from a mathematical argument for coverage. The present development puts both in Lean. This document is a guide to the checked arguments. Its explanations and the optional generator can be removed without affecting the proof.

## 1. Predicates and endpoint conventions

[Sharp.lean](Sharp.lean) defines `PrintedAt d` and `RoundedAt d`. Each quantifies over every eligible seed, then chooses **one** permanent cutting of the day-d word for the 92 tests together. The two inequalities are inclusive. The seed is any list of natural numbers except the empty list and the list containing two 2s. Day zero is the seed. [Audit.lean](Audit.lean) states `exact_days` with the quantifiers, arithmetic and original table names expanded.

For species j, let C count its entries in the cutting and T count all entries including transuranic atoms. Let S = 10¹⁵ and U be the last-place unit in Lean’s integer scale. The two pairs of bounds can be written as

| Table | B | F | Inequalities |
|---|---:|---:|---|
| Printed | printed j | S | (B − U) T ≤ F C ≤ (B + U) T |
| Rounded | 2 × rounded j | 2 S | (B − U) T ≤ F C ≤ (B + U) T |

A query fixes the table, the species and a side. The lower score is F C − (B − U) T. The upper score is (B + U) T − F C. Each is an integer and is additive over independently evolving pieces. Nonnegativity of the relevant score gives the desired inequality.

## 2. From arbitrary seeds to inputs of the machine

[CertInput.lean](CertInput.lean) proves `day2_accept` directly from the original run-length rule. Read the **runs of day one**, whose descriptions form day two. Day one consists of count and symbol pairs. Consecutive even positions contain distinct symbols because the original runs were maximal. A run starting at an odd position has length at most three. One starting at an even position has length at most two.

The grammar remembers the parity of the next position, the previous run value, the last even-position value, and an end mode. It rejects repetitions of a small value at consecutive even positions. The mode distinguishes the empty input, the sole pair (2,2), and an eligible termination. A day-one word ends at a pair boundary. The two preimage lemmas in the repository justify the end exceptions. This argument has no input length cutoff.

Only after forming the day-one runs do we represent every symbol outside 1, 2 and 3 by 4. The proof permits two such representatives to agree even when the original symbols differ. This over-approximation is harmless because every genuine input is accepted and every accepted transition is checked. An outside symbol includes zero.

The day-two input passes through seven successive copies of look-and-say, each retaining its unfinished run. The equality between a flushed machine and the true day-seven iterate is the library’s `machine_day`. A pending output buffer is split only at permanent boundaries. The proof uses `stripAll_ok` with its arbitrary continuation clause and `atoms_ok` at a terminal edge. These clauses justify adding counts from adjacent output blocks.

## 3. Certified arithmetic for one day-nine block

[CertWords.lean](CertWords.lean) proves `hit_sound`. As the block evolves, split at permanent cuts. Once a piece is one of the 94 representative species, remember its index i and the number n of steps still to go until day 24. A number 100n + i encodes this pair. The test `shape` verifies that the piece settles in time and that each recorded list of hits equals the one computed by the kernel.

For day 259, add the contributions `scnt j (n+235) i` and `stot (n+235) i` over all hits. For day 285 use 261 in place of 235. The day counts are exact because 9 + 15 + 235 = 259 and 9 + 15 + 261 = 285. The proof constructs the actual permanently evolving species lists realizing the counts. Each species hit uses the original theorem `cnt_species`.

## 4. Three sets of bounds replace 368 separate graph checks

Each query needs its own arithmetic verification on every output block. Only the graph argument is shared. The coordinate assignment is

| Coordinate | Queries |
|---:|---|
| 0 | All 184 lower inequalities and 182 of the upper inequalities |
| 1 | Upper bound for printed rhodium, j = 79 |
| 2 | Upper bound for rounded rubidium, j = 42 |

For coordinate i and block w, let Wᵢ(w) be its stored integer weight, after subtracting 400,000. For every one of the 368 queries the kernel checks on all 503 blocks that

    score(w) ≥ Wᵢ(w) × U × 10²⁶.

This is an exact one-sided bound. The generator finds candidate weights by taking the minimum of rounded-down scores divided by U × 10²⁶ within each group. Lean only needs the inequality itself. The three values are represented as base-one-million digits with a common offset. The predicate `valueTest` cross-multiplies using natural numbers, and `Query.value` proves its meaning for signed scores.

[CheckNumbers.lean](CheckNumbers.lean) verifies the shapes and the two sides of both tables for every j. [CertScore.lean](CertScore.lean) sums the bounds over a list of pieces, including the accumulated offsets. Every lookup checks equality of the recovered word with the requested word. A coincident key cannot substitute a different word.

## 5. Why finitely many checks cover arbitrarily long paths

The table has 3,722 nonterminal states. Each stores the grammar information, seven pending runs, the output buffer, and three integer credits. The balance for a transition from a to b with emitted blocks L is

    Vᵢ(b) ≤ Vᵢ(a) + Σ Wᵢ(w),   w in L.

The virtual end has zero credit. The ordinary start also has zero credit. A transition with no output is covered by the same inequality, with an empty sum. Summing along a finite accepting path cancels every intermediate Vᵢ. Cycles may be repeated arbitrarily often. Thus total block weight is nonnegative and so is every query’s true score.

[CertGraph.lean](CertGraph.lean) proves the lookup, continuation and end lemmas. It verifies that a recovered state equals the required machine state, including its pending buffer. [CheckEdges.lean](CheckEdges.lean) proves `closed` for the table and `start` for the initial state by kernel evaluation. The generator counts 26,224 transitions including terminations. The formal proof quantifies over the actual alternatives allowed at every state, so it does not assume these reported counts or require a minimal graph.

[CertLift.lean](CertLift.lean) proves `runs_paid` by induction across the outside symbols. Each outside value ends a permanently separate piece. The verified substitution rule restores its actual value, preserving the common counts and full denominator. `certified` then gives the desired nonnegative score for every eligible seed. In [Sharp.lean](Sharp.lean), `every_string` supplies a cutting and the imported `ChemicalSharp.unique_cutting` forces the score witnesses for every query to agree with that cutting. This supplies the simultaneous quantifier.

## 6. Strictness and exact first days

[Strict.lean](Strict.lean) checks the complete start vertex again with all three initial credits reduced by one. The end still has credit zero. Consequently the signed score for each query is at least U × 10²⁶, a strictly positive integer. This is a gap in the cross-multiplied score. The denominator T varies, so this argument alone gives no fixed positive distance in normalized shares. It does rule out a tie on every finite day from 285. Lean also checks grid membership, unit positivity and the filter listing exactly the fifteen printed entries that miss nearest rounding.

The two failures in [Boundary.lean](Boundary.lean) are exact integer comparisons.

| Seed | Day | Species | Share error in last-place units, approximate |
|---|---:|---|---:|
| 2212212212233312 | 258 | Rh, index 79 | +1.002978042148 from the printed center |
| 11211322112 | 284 | Rb, index 42 | +0.500816500867 from the rounded center |

If all eligible inputs satisfy the assertion on day d, the same holds on day d + m by using day m of the seed as a new eligible input. The only inputs reaching the empty seed or `[2,2]` are those seeds themselves. This is `TableReview.shift`. An earlier successful universal day would therefore contradict the corresponding failure. Conversely, the two new upper bounds propagate to every later day. This proves `printed_iff`, `rounded_iff` and `earliest`.

The result concerns the two numerical tables in the pinned Lean project. The transcription of Conway’s printings is a separate historical question addressed in the earlier reader report.
