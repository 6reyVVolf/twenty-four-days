*About this folder. Added on 17 December 2026, when it was put into this repository; not the reviewer's words.*

The two Lean files here, `ConwayGrowth.lean` and `Audit.lean`, were written by ChatGPT, one of the two AI reviewers of the files about lengths in [`../lean`](../lean). They came back with its review, and they are here as they came: their SHA-256 sums are the ones in `Verification.txt`, which is the reviewer's record of its own build, and the workflow holds the files to those sums.

Below the line is the reviewer's own README. It is changed in the two places marked *[changed]*, because in the reviewer's archive the library stood in a folder `vendor/LookAndSay`, and here it is this repository's own [`../lean`](../lean). The 32 files of that folder were compared with `../lean` as it stood at revision `5479134`, byte for byte, and are the same. `lakefile.toml` and `lake-manifest.json` differ from the reviewer's in that one path and in nothing else.

What was checked in the session that received the files. It was a run of Claude, on a machine that mathlib's cache of compiled files could not be fetched to, so it could not build the part that needs mathlib.

- The finite certificates need no mathlib. A script cut them out of `ConwayGrowth.lean`, with ℤ and ℕ written as `Int` and `Nat`: the 71 steps of the calculation modulo 5 with their joining (`orbit_check`), and the two sign patterns. Lean's kernel accepted all of it against a build of `../lean`, in 5 minutes 41 seconds.
- The arithmetic again, with a computer algebra system (sympy) and none of the reviewer's code: Conway's polynomial has no factors over the integers; modulo 5 it is one factor of degree 71, and modulo 2, 3, 7, 11 and 13 it is not; it has three real roots, one of them positive; and that one lies strictly between the two hundred-place numbers of `conway_bounds_100`.
- The reviewer's own script and its Lean file of further checks, which are in [`../lean/review`](../lean/review), were run unchanged and print what its report says.
- Not done there: a build of these two files with mathlib. The workflow [`growth.yml`](../.github/workflows/growth.yml) does it on GitHub's machine. It fetches mathlib's cache, builds, runs `Audit.lean`, compares the seven axiom lists with `Verification.txt`, and replays the declarations of `ConwayGrowth` through the kernel with leanchecker. The Actions tab shows whether it passed.
- No person has read these two files.

*Added on 18 December 2026; not the reviewer's words either.* Conway's paper of 1986 (Eureka 46, page 16) says that Richard Parker and he proved the equation of degree 71 irreducible by reading it modulo 5, with repeated fifth powers of the decay matrix. The proof below works modulo the same prime, with 71 steps of taking fifth powers. The paper was read in a session on that day, after these files had come; see "How much of each element" in [`../lean/README.md`](../lean/README.md). Nothing below the line was changed.

---

# Conway’s constant and the growth of look-and-say strings

For every nonempty list of natural numbers except `[2,2]`, the ratio of
successive lengths converges to the unique positive real root of Conway’s
polynomial. Its minimal polynomial over ℚ is exactly that polynomial, so the
limit has algebraic degree **71**. The convergence is uniform in the starting
list.

For the shortest route into the statement, open [Audit.lean](Audit.lean).
The theorem `LookAndSay.growth_from_original_data` spells out the sum of the
72 coefficients and the lengths after days $n$ and $n+1$. Its type uses the
original `LookAndSay.conway` and `LookAndSay.day` together with mathlib
operations. The full proof is in [ConwayGrowth.lean](ConwayGrowth.lean).

## Build and check

Install Lean through elan and have Git available. Run these commands in this
`ConwayGrowth` directory from a shell with `awk`. *[changed: it was "the extracted `ConwayGrowth` directory"]* The first command
fetches the mathlib cache for the imports used in the proof.

```sh
lake exe cache get $(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' ConwayGrowth.lean)
lake build
lake env lean Audit.lean
```

Alternatively, `lake exe cache get` fetches the entire mathlib cache. The first
build needs network access for the dependencies. Allow several minutes for
the finite calculations in the original project and the new irreducibility
proof. The audit is quick once the build finishes.

The audit prints the axioms for the theorem stated directly in terms of the
original data and for the main intermediate results. Each list should read
`[propext, Classical.choice, Quot.sound]`. The main file also checks eight
axiom reports with `#guard_msgs`. All 71 modular transitions are proved by
`decide +kernel`. No external certificate checker, Python installation or
native evaluation axiom is required.

## Where to look

All names in this table are in the namespace `LookAndSay.ConwayProof`.

| Declaration | What Lean proves |
| --- | --- |
| `conway_growth` | The root characterization, algebraicity, exact degree and all eligible ratio limits together |
| `positive_root_iff` | A positive real number solves the equation exactly when it equals `conwayConstant` |
| `growth_tendsto_conway` | The usual real-valued `Tendsto` theorem for any eligible starting list |
| `growth_uniform` | For each positive tolerance, a single cutoff works for every eligible list |
| `ModFive.orbit_check` | The 71 successive fifth-power reductions return the vector for $X$ |
| `irreducible_Q` | The polynomial with the original coefficients is irreducible over ℚ |
| `conway_minpoly` | The minimal polynomial over ℚ equals `poly ℚ` |
| `conway_degree` | The natural degree of that minimal polynomial is 71 |
| `conway_bounds_100` | Strict bounds in an interval of width $10^{-100}$ using the original 100-place estimate |

## Why the proofs work

**Identifying the limit.** Let $C$ be the polynomial built from the original
list in increasing degree. The integer bounds in `growth_limit` put all the
ratios, for all sufficiently large days and all eligible seeds, into one
arbitrarily short interval. Completeness of ℝ gives a limit for the seed
`[1]`. The same interval contains that limit, which gives uniform convergence.

Divide `length_recurrence`, a recurrence for the daily gains, by the current
length. Induction on the coefficient list shows that its limit is
$(L-1)C(L)$. The lower estimate in `growth_3` gives $L\ge 1.303$, hence
$C(L)=0$. This is where using gains matters.

The coefficients of $(1+Y)^{71}C(1/(1+Y))$ are strictly negative, so
there is no root in $(0,1]$. In $C(1+Y)$ the first 17 coefficients are
strictly negative and all remaining coefficients are positive. Induction on
this initial negative block shows that after a nonnegative value at $Y\ge0$,
all larger arguments give strictly positive values. This proves uniqueness.
The definition of `conwayConstant` uses the polynomial alone.

**Proving minimality.** In characteristic five, evaluation of a coefficient
vector after one reduction step is the fifth power of its previous value at
any root of $C$. The checked vectors show that 71 iterations return $X$. For
an irreducible divisor $g$ of $C$ over the field with five elements, apply
this calculation to the root in the quotient by $g$. It follows that
$g$ divides $X^{5^{71}}-X$, so its degree divides 71. Direct evaluation
excludes all five possible roots in the ground field. Since 71 is prime,
$g$ has degree 71 and is associated to the reduction of $C$. Monicity and
Gauss’s lemma give irreducibility over ℚ. Together with the root equation,
this identifies the minimal polynomial.

## Inputs and verification

- The toolchain is Lean 4.37.0. The manifest pins [mathlib v4.37.0](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) and its dependencies.
- The original Lean library is this repository's [`../lean`](../lean). *[changed: in the
  reviewer's archive it was a copy under `vendor/LookAndSay` with its MIT license,
  unchanged from [6reyVVolf/twenty-four-days, commit 359721b](https://github.com/6reyVVolf/twenty-four-days/tree/359721b2cc415f4508012173633b9d43d456b7f9/lean).]*
- This is a separate Lake project. It adds mathlib to the extension and
  leaves the original library’s dependencies unchanged. To use only the
  new source file, make both `LookAndSay` and mathlib available in the
  importing project.

See [Verification.txt](Verification.txt) for the input hashes, local build
results and printed axiom lists. Lake’s `allowNonModules` setting lets this
extension import both the original library and mathlib without changing the
original sources.
