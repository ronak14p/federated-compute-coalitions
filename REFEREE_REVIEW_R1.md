# Referee Report (Round 1): Lane 2 — Coalitional Stability, Core Phase Transitions, and Verification Equilibria in Federated Compute Pools

Final Verdict: APPROVE
Blockers: 0

Reviewer role: independent cross-family mathematical and formal-verification referee.
Toolchain: Lean 4.33.1, Mathlib v4.33.1, Python 3 (standard library only), Tectonic.

---

## 1. Summary of the submission

The paper studies transferable-utility games for federated compute pools. It has four strands:

1. **Symmetric contention game** `F(k) = k(c + (k-1)(a - b(k-2)))`. It gives sharp thresholds, in units of `h = b(n-2)`: superadditivity at `2a ≥ 3h`, core non-emptiness at `a ≥ 2h`, convexity at `a ≥ 3h`, and "all mergers weakly lose" exactly at `a ≤ 0`.
2. **Three-rank barrier game** (two fast ranks, one edge rank), with pair values `a`, `b`, `b` and grand value `g = rD - f`. It covers:
   - the core triangle and the speed cutoff `r ≥ (a+f)/D`;
   - closed-form Shapley payments `W`, `E`;
   - Shapley inclusion iff `g ≥ a + b/2` in the dominant-pair regime;
   - the Shapley deficit `[(2a+b-2g)/3]_+`;
   - a two-branch nucleolus;
   - the identity `δ_Sh + (4/3)d = b/3` on the gap `a < g < a + b/2`.
3. **Memory-unlock (simple) games.** These have:
   - a veto criterion for core non-emptiness;
   - an exact equal-capacity quota least-core deficit `U(1 - m/n)`;
   - a balanced-weight certificate giving `ε* = U - U/K`.
4. **Verification.** The paper covers:
   - committed audits, with `q* = e/T`, feasibility `T ≥ e`, and minimum overhead `v_c e/T`;
   - the simultaneous inspection game, with a full equilibrium table for `T > e`, `T = e` and `T < e`, and no honest equilibrium;
   - the verification-adjusted core, `s ≥ v_c e/T` with strict contraction;
   - the collateral floor `B_min = max{0, e - R, v_c e/s - R}`;
   - a cost limit and a strict-deterrence test.

## 2. Formal verification audit

| Check | Result |
|---|---|
| `lake build --offline` | exit 0, "Build completed successfully (3011 jobs)", no warnings and no errors |
| Per-file recompilation (`lake env lean <file>` on all 5 files, to rule out cached-log suppression) | every file rc = 0, empty output (no warnings) |
| Banned tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `extern`, `set_option`) | none present in any project `.lean` file |
| `python3 audit.py` | `PASS 65/65 theorems in 5 Lean files. Dependencies: ['Classical.choice', 'Quot.sound', 'propext']` |
| Manuscript map check (inside audit.py) | `PASS manuscript map: 65 declarations, 18 numbered results` |
| Theorem count by file | PoolGame 10, CoreTransitions 18, Allocations 16, Verification 15, root 6 (total 65) |
| `lakefile.toml` | `autoImplicit = false`, `relaxedAutoImplicit = false` |

### 2.1 Faithfulness of the core definitions

I read every definition and every proof in full.

- **`Efficient`, `Imputation`, `Stable` (ε-core), `Core`, `Least`.** These are standard. `Stable` quantifies over all `S ⊆ N`, including `∅` and `N`. This makes every least-core deficit non-negative for normalized games. The convention is disclosed in Section 3 ("including the empty and full sets") and used consistently.
- **`Super` and `ConvexGame`.** These are the standard superadditivity (over disjoint pairs of subsets of `N`) and supermodularity (over all pairs of subsets of `N`).
- **`Balanced`.** This uses non-negative weights on `N.powerset`, with each node covered with total weight exactly 1. `coverIdentity` and `balancedBound` give the Bondareva–Shapley obstruction direction correctly, and `balancedObstruction` is a genuine empty-core certificate.
- **`Marginal`.** This inductive type faithfully encodes the marginal vector of an admission order: each step inserts a fresh `i ∉ S` with `x i = v(S ∪ {i}) - v(S)`. `marginalCore` is a genuine proof of Shapley's 1971 inclusion theorem. `convexAverage` extends it to averages of any non-empty finite list of such vectors.
- **`Best`, the three-rank (pre)nucleolus certificate.** I checked by hand that `Best` is a sound lexicographic-optimality certificate:
  - (i) `d` is the maximal common slack.
  - (ii) Every efficient vector attaining slack `d` has the same `Z`. With `X + Y = g - Z`, the slacks `Z` and `X + Y - a` are therefore common to all first-stage optima.
  - (iii) The point uniquely maximizes the minimum of the remaining four slacks.

  From (i)–(iii), a counting argument on the ascending sorted slack vectors shows the point strictly lexicographically dominates every other efficient vector. So `Best` implies prenucleolus. Where `d ≥ 0`, the point is individually rational and this coincides with the nucleolus, as the paper states.
- **`BR` and `Nash`.** For a binary action with expected payoff linear in one's own mixing probability, `BR` gives the exact best-response correspondence. `Nash` couples the worker's gain `e - qT` and the inspector's gain `pL - v_c` correctly.
- **`Joint` and `bondFloor`.** These faithfully encode "there exists an audit rate in `[0,1]` that is weakly incentive compatible and whose expected cost fits within the surplus `s`".

### 2.2 Sharpness and non-vacuity

- **Phase thresholds.** Each threshold is a genuine biconditional on the actual Finset game: `syncSuper`, `syncCore` and `syncConvex` for `2 ≤ |N|` and `b ≥ 0`. The necessity directions use explicit blocking certificates (a singleton plus the deletion `N \ {i}`; two distinct one-member deletions; the size `n - 1`).
- **Witnesses.** `symmetricWitness` exhibits every regime in the merger table at `n = 4, c = 10, b = 1`. It includes negations, so the gaps between thresholds are non-empty.
- **Triangle core and speed boundary.** `triangleCore` and `speedBoundary` are iff statements. `whaleBlock` and `unrestrictedEscape` give the blocking and escape certificates.
- **Shapley results.**
  - `shareBoundary` is an iff in the dominant-pair regime.
  - `deficitFormula` is an iff for every `δ ≥ 0`, so the stated minimum is exact.
  - `separation` combines strict non-inclusion of the Shapley vector, the nucleolus certificate and a strictly positive nucleolus margin.
- **Memory unlock.** `vetoCriterion` and `quotaCore` are iff statements. `quotaLeast` and `unlockCertificate` establish both attainment and optimality, which is the `Least` definition.
- **Verification.**
  - `mixedNash`, `weakBond` and `knifeNash` are full characterizations of the equilibrium set; they establish uniqueness, not just existence.
  - `adjustedCore`, `jointTest`, `collateral`, `costLimit` and `strictJoint` are all iff statements.
  - `contraction` shows that the adjusted feasible set is a strict subset of the original.
- **Hypotheses.** I found no vacuous hypotheses. All hypotheses are satisfiable, and the root-module witnesses instantiate them with concrete rationals. I found no hidden tautologies. The only pure ring identity presented as a result is the identity `δ + (4/3)d = b/3`, and its two inputs are separately proved to be the deficit and the nucleolus margin.

### 2.3 Lean–prose alignment

I compared each theorem and proposition statement in `main.tex` against the cited declarations. All 18 rows of the declaration map are accurate, every cited name exists, and every declaration appears exactly once. The interface choices are honestly disclosed in Section 8:

- the anonymous Shapley value as a uniform rank mean (`rankMean`);
- the three-rank Shapley value as the six-order closed form (`phi`);
- the reduced convexity test `ConvexTri`;
- the real-valued block sizes in `MergeTest`;
- the absence of a general nucleolus algorithm.

## 3. Independent numerical verification

`python3 verify.py` passes with assertions enabled. Counts: 630 symmetric cases, 516 three-rank cases, 507 quota/veto cases and 2880 audit/Nash/collateral cases, plus every manuscript example. Its Shapley computation uses an independent permutation implementation, and its nucleolus uses vertex enumeration rather than the closed forms, so the script is not self-checking.

I then ran my own in-memory checks, with no files left behind:

- **Symmetric game.** I brute-forced all subset pairs for `n ≤ 6`, `b ∈ {0,1,2}`, `a ∈ [-3,19]` and `c ∈ {10, 0, -5}`, checking superadditivity, supermodularity and the core (equal split suffices by symmetry). There were **0 mismatches** against `2a ≥ 3h`, `a ≥ 3h` and `a ≥ 2h`.
- **Three-rank Shapley value.** Permutation averages match `W = g/3 + (a-b)/6` and `E = (g-a+b)/3` on 8 parameter triples.
- **Three-rank nucleolus.** An exhaustive 1/16-grid lexicographic search matches the closed form on every grid-representable case:
  - `(4,2,9/2)` gives `(17/8, 17/8, 1/4)` with `d = 1/4`;
  - `(4,2,12)` gives `(4,4,4)`.

  The one off-grid case, `g = 13` with target `13/3`, was confirmed to beat the grid optimum. The identity `δ + (4/3)d = b/3` holds on the gap.
- **Inspection equilibria.** A brute-force 1/40 grid over `(p,q)` at `e = 2, L = 6, v_c = 3` gives:
  - `T = 4`: the unique equilibrium `(1/2, 1/2)`;
  - `T = 1`: the unique equilibrium `(1, 1)`;
  - `T = 2`: the segment `p ∈ [1/2, 1]`, `q = 1`.

  This matches the theorem and Example 7.5.
- **Escrow floor.** A brute-force search for the minimum feasible escrow at `(R,e,v_c,s) = (1,2,3,1)`, `(1,2,1,2)` and `(3,2,1,2)` gives `5`, `1` and `0`, matching `B_min`.
- **Hand checks.** I checked by hand:
  - the reduction of the production template to `c = c0 + αc0²` and `a = αc0² - β0`;
  - the balanced deletion certificate `nρ(n-1) > F(n) ⟺ a < 2h`;
  - every number in Examples 7.1–7.6: the merger table, the speed table, `11/6`, `5/6`, `1/3`, `17/8`, `1/4`, `2/3`, the quota deficits `2` and `0`, `(1,1,4)` versus `(0,0,6)`, the costs `6/5`, `1` and `6/7`, and the price-4 infeasibility.

Every manuscript value agrees with both the Lean witnesses and `verify.py`.

## 4. Manuscript, metadata and hygiene

- **PDF build.** A scratch recompilation of `main.tex` with Tectonic succeeds. The log has no overfull or underfull boxes, no undefined references and no multiply-defined labels. The extracted text is byte-identical to the shipped `main.pdf` (9 pages, letter size). `pdftotext` shows no `??`.
- **References.** The DOIs and bibliographic data for Shapley (1953, 1967, 1971), Schmeidler (1969), Avenhaus–von Stengel–Zamir (2002) and the two Megatron-LM arXiv identifiers are accurate.
- **Metadata files.** `README.md` is accurate: it reports 18 results and 65 declarations, gives the reproduction commands, and states that both scripts need assertions enabled. `CITATION.cff` is well-formed CFF 1.2. `LICENSE` is a clear dual license (CC BY 4.0 for the manuscript, MIT for the code).
- **Checksums.** `sha256sum -c SHA256SUMS.txt` reports all 15 files OK.
- **Leak scan.** I found no internal tracking markers, no private home-directory paths, no private-range network addresses, no host nicknames and no email addresses in `main.tex`, the `main.pdf` text, any `.lean` or `.py` file, `README.md`, `CITATION.cff` or `LICENSE`.

## 5. Optional, non-blocking suggestions

1. **Theorem 6 (`share`), last sentence: make the scope explicit.** The sentence "Throughout the core region `g ≥ a` …" is correct only in the dominant-pair regime `0 ≤ 2b ≤ a`, which is the hypothesis of `deficitFormula`. The definite description "the core region `g ≥ a`" implicitly fixes that regime, and the proof states it. Outside the regime the formula can fail: the paper's own asymmetric-unlock case `(a,b,g) = (0,U,U)` has a non-empty core and a Shapley deficit of `U/6`, while the formula gives `0`. Suggested wording: "For `0 ≤ 2b ≤ a`, throughout the core region `g ≥ a` …".
2. **Unused definition `pool`** (`PoolGame.lean`, line 9). It appears in no theorem. Either add a one-line `ring` lemma showing that `pool` with equal capacities and the cubic barrier equals `sync (c0 + αc0²) (αc0² - β0) b`, so the Section 3 reduction is machine-checked, or remove the definition.
3. **Three-rank interfaces.** Consider proving `ConvexGame (range 3) v ↔ ConvexTri a b g` and identifying `phi` with the six-order average of `Marginal` vectors. This would turn the disclosed definitional interfaces into theorems. Both identities were independently confirmed here.
4. **General Shapley value.** "In particular this holds for the Shapley value" in Theorem 5 relies on the (standard, disclosed) identification of the Shapley value with the average over all admission orders. An explicit sentence in Section 8 naming this as the only unformalized step would help readers.
5. **Citation.** The text names the Bondareva–Shapley theorem but cites only Shapley (1967). Consider adding O. N. Bondareva (1963), *Problemy Kibernetiki* 10, 119–139.
6. **Example 7.5.** `inspectionWitness` proves weak incentive compatibility at `q = 1/2`. The exact indifference equality is checked only in `verify.py`. A one-line equality conjunct would make the Lean witness match the prose word for word.

## 6. Conclusion

The formalization is clean and kernel-checked: 65 theorems use only `propext`, `Classical.choice` and `Quot.sound`. The definitions are standard and contain no loopholes. Every phase transition is proved in both directions, with explicit blocking certificates. The verification-adjusted core is genuinely coupled to the same fast-pair constraint that limits the Shapley rule. Independent brute-force checks confirm every formula and table entry. The manuscript compiles cleanly, the declaration map is exact, and the interface limits are honestly scoped. The suggestions above are optional refinements. On these grounds I recommend acceptance.

Final Verdict: APPROVE
Blockers: 0
