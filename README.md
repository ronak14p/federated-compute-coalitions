# Coalitional Stability, Core Phase Transitions, and Verification Equilibria in Federated Compute Pools

Ronak Patel, Avon Labs · December 2026

[Paper](main.pdf) · [LaTeX](main.tex) · [Lean entry point](FederatedComputeCoalitions.lean) · [Citation](CITATION.cff)

## Results

- Directed-pair sharding gains and ordered-triple congestion separate the threshold for superadditivity from those for a nonempty core and convexity.
- In a two-fast, one-edge pool, the fast pair blocks every efficient split with a nonnegative edge payment below the speed cutoff. Above it, average marginal contributions can still fail the pair constraint. The nucleolus maximizes minimum slack and resolves the remaining tie.
- Weighted memory unlock has a veto criterion. The equal-capacity quota has a closed least-core formula. The weighted deficit result requires matching balanced weights and a feasible payment certificate.
- Committed verification and simultaneous inspection have different equilibrium predictions. The escrow floor uses expected expenditure and weak incentive compatibility. Strict deterrence has a separate test.

The manuscript's Section 8 maps 18 numbered results to 65 Lean declarations. The formalization uses reduced coalition constraints for three ranks, rank averages for anonymous games and sign conditions for binary best responses. It models neither a measured GPU system nor an implementation of a verifier.

## Reproduce

Use Lean 4.33.1 and Mathlib v4.33.1 with the dependencies from the Lake manifest already cached for offline work. Python 3.10 or later needs only the standard library. The PDF uses Tectonic with its TeX bundle. The local environment helper is optional outside the prepared workspace.

```bash
if test -f env.sh; then source env.sh; fi
nice -n 15 lake build --offline
nice -n 15 python3 audit.py
nice -n 15 python3 verify.py
nice -n 15 tectonic main.tex
```

The audit checks project sources, queries each result's dependencies, writes `lean_check.log` and compares the declaration list with the manuscript. The independent verifier enumerates rational examples, marginal orders, slack intersections and pure deviations. Both scripts require Python assertions to be enabled.

Run `sha256sum -c SHA256SUMS.txt` on the distributed files before regenerating the PDF. PDF metadata may change on recompilation.

The manuscript is licensed under CC BY 4.0. Code and software documentation use the MIT license. See [LICENSE](LICENSE).
