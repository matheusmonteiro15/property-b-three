# Property B Number $m(3) = 7$ in Lean 4

[![CI](https://github.com/matheusmonteiro15/property-b-three/actions/workflows/ci.yml/badge.svg)](https://github.com/matheusmonteiro15/property-b-three/actions/workflows/ci.yml)

A standalone Lean 4 / Mathlib formalization proving that the third Property B number is $m(3) = 7$, matching `PropertyBNumber.propertyBNumber_three` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/PropertyB.lean).

## Mathematical statement

For a finite $n$-uniform hypergraph, **Property B** means the ground set admits a $2$-colouring with no monochromatic edge. The Property B number $m(n)$ is the minimum number of edges of a finite $n$-uniform hypergraph without Property B.

We prove:

$$m(3) = 7.$$

- **Upper bound ($m(3) \le 7$):** witnessed by the Fano plane on `Fin 7` (7 edges of size 3), where every $2$-colouring leaves at least one line monochromatic.
- **Lower bound ($m(3) \ge 7$):** every $3$-uniform family $F$ with $|F| \le 6$ admits a proper $2$-colouring (`PropertyBNumber.hasPropertyB_of_card_le_six`). For $|F| \ge 4$, we pick three distinct edges and construct up to three pairwise disjoint pairs covering them (splitting into the non-linear case where two edges share $\ge 2$ vertices and the linear case via private vertices), leaving at most $3$ uncovered edges. Restricting to colourings assigning opposite colours to each pair avoids all covered edges while each remaining edge is monochromatic on at most $1/4$ of the colouring space, yielding a proper $2$-colouring by finite counting.

## Repository layout (Palomar format)

- [`Challenge.lean`](Challenge.lean) — small, human-auditable statement-only surface with the verbatim definitions and theorem statement from `formal-conjectures`.
- [`PropertyBThree/Basic.lean`](PropertyBThree/Basic.lean) — complete sorry-free proof of `hasPropertyB_of_card_le_six` and `propertyBNumber_three_proof`.
- [`Solution.lean`](Solution.lean) — connects `PropertyBNumber.propertyBNumber_three` to the proof.
- [`comparator.json`](comparator.json) — configuration for `lake comparator` checking `Solution` against `Challenge`.
- [`formalization.yaml`](formalization.yaml) — Palomar `v0.4` metadata.

## Local verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

This repository is packaged for submission to the Palomar Registry via https://submit.palomar-registry.org/.
