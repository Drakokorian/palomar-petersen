# A finite fort certificate for the Zhao–Shan–Kang power-domination conjecture

**Daniel Cahill** · [Preprint](https://aixiv.online/abs/2612.11491v2) · [Statement](Challenge.lean) · [Proof](Solution.lean)

For integers c ≥ 5 and k ≥ 2, put L = ⌈2k/3⌉. The power domination number of the generalized Petersen graph P(ck,k) equals L if 2k has remainder 1 modulo 3. In the other two residue classes it is either L or L + 1.

## What the proof covers

The two layers each have ck vertices. Edges connect corresponding vertices, consecutive outer indices and inner indices at distance k modulo ck. Observation starts with the seeds and their neighbours, then an observed vertex can force its only unobserved neighbour. The theorem explicitly exhibits an attained minimum. It leaves the choice between the two possible values open when the remainder is zero or two. The case c = 4 is outside Conjecture 9.

- `GP.powerDomination` — Conjecture 9, both residue clauses

## Proof outline

The upper bound uses spaced seeds. For the lower bound the proof lifts observations to a periodic grid and checks finite row masks for obstructions to propagation. The resulting constraints on runs of occupied columns give the bound by cyclic counting. A covering argument handles small parameters. The Lean proof checks the masks internally.

## Sources and earlier work

- [Power domination in the generalized Petersen graphs](https://doi.org/10.7151/dmgt.2137). Conjecture 9 on page 711 gives the parameter range and both conclusions.
- [Earlier Lean work](https://aixiv.online/src/2612.11491v2). Port of the accompanying Lean 4.19.0 standalone development. GP.powerDomination combines GP.gammaP_spec with GP.conjecture9 so the minimum is specified without importing a choice of minimizer.

## Reproduction

Lean 4.37.1 with its standard library. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The statement in `Challenge.lean` has deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

OpenAI GPT-6.2 Astra Ultra contributed the original mathematics, code and draft. OpenAI ChatGPT and Codex produced the Lean formalization, data checks and revision. OpenAI Codex (GPT-6) ported the proof to Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.
