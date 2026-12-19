# The first days for Conway’s two tables

Reader supplement to [PR 5](https://github.com/6reyVVolf/twenty-four-days/pull/5), reviewed at [9f2752d](https://github.com/6reyVVolf/twenty-four-days/tree/9f2752d46cb398b0f07456d3b8249b6079637b70/lean). All dates count the input as day zero. Symbols and integer data in this package come from that revision. For each common species its share is its count divided by the total number of atoms in a permanent cutting.

## Status and reproduction

The first days are **259 for the printed table** and **285 for the rounded table** by the computer-assisted argument below. The lower bounds are Lean theorems. The upper bounds use a finite computation in Python with a mathematical argument for coverage. This supplement makes no claim that Lean verified the graph computation. The two graph constructions share the species data, the seven-stage machine, the join checks and the arithmetic.

Run `python3 verify.py` in the extracted directory. Python 3.12 was used, with only the standard library. The default uses the smaller graph. Include `--both` for both graphs. Adding `--lean /path/to/twenty-four-days/lean` also checks the bundled TSV against the source. The TSV includes digit strings whose leading and trailing digits matter. Read the abundance columns as text to keep trailing zeros. No network access is needed for the standalone calculation.

To replay the Lean work, use a checkout of that revision and Lean 4.37.0 on PATH. From the extracted directory run

```bash
bash check-lean.sh /path/to/twenty-four-days/lean
```

The script runs Lake, builds the two review dependencies in a temporary directory, compiles the six supplemental modules, prints axiom reports, and asks leanchecker to replay the supplement. It creates no source files in the repository. The supplied run logs record the checks. The new proofs use the PR's definitions directly.

For the optional comparison with the typeset reprint, download [Eureka 65](https://tomrocksmaths.com/wp-content/uploads/2019/07/eureka_65.pdf#page=18) and run `python3 check_printing.py /path/to/eureka_65.pdf` with Poppler’s pdftotext on PATH. Page 18 has the full table. This compares the literal abundance strings and reconstructs the last column by deriving the element with the next higher atomic number. The [1987 reprint](https://sites.math.rutgers.edu/~zeilberg/EM12/ConwayWW.pdf#page=5) was checked visually. Neither PDF is bundled. The SHA-256 file identifiers of the two printings used were

- Eureka 65 — `e4edc5da72d46cff3d8fcb6d66ca6f36cdcc3142d89091eef56ff3595e958e2a`
- 1987 reprint — `bed94d441b1fc2e58ea672e2a3a6b422399a076f6de31cdb810030e38974a9a2`

## 1. One day suffices

Fix a property of the resulting string, such as admitting a cutting satisfying all 92 bounds. If it holds at day d for every eligible input, it holds at every later day. Write n = d + m and apply the fixed-day assertion to day m of the original input. The shifted input remains eligible because the only preimage of [] is [] and the only preimage of [2,2] is [2,2]. See `TableReview.shift`, which uses `day_eq_nil` and `day_eq_22`.

## 2. Two failures

| Input | Day | Species | Occurrences | Total atoms | Signed error in last-place units |
|---|---:|---|---:|---:|---:|
| 2212212212233312 | 258 | Rh (79) | 231558607286693950260634332 | 539927078300759561182694608897 | +1.002978042148 |
| 11211322112 | 284 | Rb (42) | 19094348967737497754604603826 | 242689810951175188973198096901174 | +0.500816500867 |

The first row uses the printed center. The second uses the rounded center. Both exceed their upper endpoints. The positive integer excesses after clearing denominators are 16079255958901981420539713260 and 396312882289089816404710689854, respectively. The second comparison doubles both sides to express a half-unit.

`Boundary.lean` checks the first input at day 10 and the second at day 17, then propagates the counts 248 and 267 days using the formally verified decay table. It invokes uniqueness to exclude an alternative cutting. Existence at the witness days also follows from `every_string`. The statements `not_on_258` and `not_on_284` are the precise negations of the relevant universal fixed-day assertions.

## 3. How the graph covers all inputs

The default graph reads the runs of **day one**. A day-one word is a sequence of pairs (count, original symbol) where consecutive original symbols differ. Hence it has even length, adjacent even positions (positions 2, 4, 6, …) carry different symbols, and each run contains at most one even position. A run starting at an odd position has length 1, 2 or 3. One starting at an even position has length 1 or 2. The pair describing each such run is exactly what is written on day two.

The input part of a vertex in `run_steps` stores the position parity, the preceding run value, the most recent even-position value, and whether no run, just the single run (2,2), or anything else has been read. Every permitted next run is tried. Reject equal consecutive run values and equal successive even-position values when the value is 1, 2 or 3. Terminate only after an even number of day-one symbols. Exclude the empty input and the unique run producing just 22. The preimage facts in section 1 justify the exclusions.

Every outside value, including 0, is encoded as 4 **after** runs of day one are determined. Repeated outside labels are allowed. This loses no real input. Equality of different outside values need not be reconstructed. Each outside value on day two follows a count in {1,2,3}. If there is a next symbol it too is a count in that set. From then on every count lies in that set because a look output cannot contain a run of four. Thus a cut just after any outside value is permanent. The suffix starts with a small count on day two, and all its later first symbols are small counts. Within the piece the final outside value is an isolated symbol and remains so. Substituting 4 preserves both the number of atoms and every common count. See also `LookAndSay.never_big` in Grammar.lean, and `day_sub` in Pieces.lean.

The second graph, `pair_steps`, starts one representation earlier. It reads day-one pairs (equivalently, runs of the seed), holding back the final run of day one until it is complete. At a pair boundary it has length at most two. For each next pair one must distinguish only the previous symbol, the new count, and the new symbol. Distinct outside values among those three can be represented by 4, 5 and 6, with 4 assigned to the previous one if it is outside. The previous symbol and the new symbol must differ. The previous held run is included when forming runs of this short extension. Completed runs are emitted as day-two pairs and any final run is held back. On termination that last run is released. The state also excludes termination immediately after the sole pair (2,2). This finite alphabet suffices even for unbounded input run lengths and arbitrary natural-number symbols.

## 4. From a graph path to a cutting

Seven streaming copies of look take day-two pairs through day nine. Each copy keeps its uncompleted run. When a different symbol arrives, it emits the old length and symbol and starts a new run. At a permanent outside boundary, or at termination, each copy emits its pending run in order. Thus the machine gives exactly the day-nine string in the normalized alphabet, by induction over the stream and then over the seven stages. The prefix splitter keeps a buffer and emits short successive blocks. The list of vertices grows by exhaustive successor generation until it closes. Each edge remembers its output blocks in order, possibly none. A final edge flushes all outstanding data to a distinct terminal vertex. Every eligible seed therefore determines a finite accepting path.

The splitting heuristic in `peel` uses the prefix patterns in the PR's Split.lean. Its soundness is checked separately. The concatenation on each step is verified. For each emitted block the program evolves the literal string fifteen times to day 24 and constructs a permanent decomposition into species by backward matching. To certify each join, the last symbol on the left stays fixed under look. On the right the first symbol is read along the first-child trajectory in the decay table until a species repeats. The program checks the literal look output of each of the 94 rows, and that all internal row joins pass this test. Induction on the number of steps justifies the first-child trajectories and the continued independence of adjacent species, without assuming it in advance.

For each day-nine block, collect the first symbols of its next fifteen states starting at day nine (days 9 through 23), and all possible future first symbols starting at day 24. No predecessor may end with any of those. The program checks every pair of adjacent blocks inside each edge and propagates sets of possible preceding end symbols across all vertices, including paths of empty-output edges. It checks closure of those sets, the join condition on every edge, and nonempty output at the terminal. Consequently every sequence of emitted blocks evolves independently. This also supplies a check of boundaries across the different input pieces. A block containing 4 has it only at the end.

## 5. The integer certificates

Let S = 10^15. Given a target species j, its integer center B, its integer unit U, and multiplier f (1 for the printed table, 2 for the rounded table), let T count all atoms and C count species j. For each sign independently the edge label has weight

    U T + sign · f · (S C − B T).

Compute (T,C) by giving each day-24 atom its exact numbers of descendants after 235 or 261 further steps, then adding over the label's blocks. All weights are additive, including for transuranic descendants. The lower and upper bounds are exactly nonnegativity for signs +1 and −1 respectively. All arithmetic deciding these inequalities is integral.

For each of 184 conditions per table, construct vertex values φ. The search algorithm is dispensable for soundness. After it finishes, the verifier independently checks φ(start) = 0, φ(end) > 0 and

    φ(b) − φ(a) ≤ weight(a → b)

on **every edge**. Summing on any accepted path cancels the interior values. Every complete path has strictly positive weight, even if it traverses cycles arbitrarily often. Positivity for both signs proves the desired bound strictly and hence also with inclusive endpoints. One and the same cutting works for all conditions since the emitted blocks never depend on the weights.

| Input description | Nonterminal vertices | Edges | Distinct day-nine blocks | Edge inequalities per table |
|---|---:|---:|---:|---:|
| Day-one runs | 3,722 | 26,224 | 503 | 4,825,216 |
| Original runs | 10,329 | 174,312 | 503 | 32,073,408 |

Together with sections 1 and 2, this establishes the two thresholds subject to the stated computer-assisted proof boundary. Merely following each of the 94 species separately would miss both witnesses. Omitting the remembered even-position value from the first graph also permits spurious paths.

## 6. Other Lean results

- `StrictCheck.lean` checks the original invariant at day 280 with radius 999/2000. Thus for all eligible starts from day 304, every share is at least 1/2000 of a unit from a midpoint. This gap survives passage to any limit.
- `StrictRounding.lean` proves strict half-unit inequalities. It checks positivity and grid membership, and filters by actual violation of the printed half-unit bounds. The indices of the fifteen failures are enumerated in `exactly_fifteen`. The example in `Boundary.lean` also rules out treating 0.011 as the uniform gap at day 304.
- `LateMargins.lean` intersects the intervals of radius 0.48899 around the rounded entries and 0.81990 around the printed entries, in last-place units. A single day-309 check gives both bounds from day 333 for all eligible inputs. The distance to a midpoint is then at least 0.01101 unit. This gives a precise late-day version of the two numerical estimates in the README.
- `ShareLimit.lean` proves convergence without using either abundance table. Fix j. A band [d/Q,(d+w)/Q] carries two extra atoms on the lower side and 2Q reserve on the upper side. The initial band [0,3] works on day zero. Each non-hydrogen species has at least one path of length sixteen to holmium. Removing the child along that path leaves enough reserve to carry the pivot's distance from a band endpoint forward. The existing length comparison and the fact that each atom has one to 42 symbols bound the pivot's contribution from below. Once there are enough atoms for the additive reserves, one can move the endpoint opposite the pivot inward. The width decreases by the fixed factor c/(c+1), with c = 42·factC + 41. Iteration and the library's Bernoulli inequality give intervals of width 1/k for every positive k. In ordinary real analysis the uniform Cauchy criterion gives a single limit for each species. Its positivity follows from the existing lower bounds. To see existence directly, fix the seed 3. Its late shares differ pairwise by at most 1/k, so this sequence is Cauchy and has a real limit. Every eligible sequence shares each of these closed late intervals, which contain that same limit. This also proves uniformity over seeds. The Lean file establishes the integer interval formulation, without naming a real-valued eigenvector.
- `Consequences.lean` transfers the results to every cutting using `ChemicalSharp.unique_cutting`. It also proves separate aggregate bounds on atoms outside the common list by summing the original lower bounds. Those estimates are independent of the convergence proof.

## 7. Next formal target

The next formal target is to certify the small graph and the potential inequalities in Lean. The mathematical proof above would then have the same verification status as the two lower bounds.
