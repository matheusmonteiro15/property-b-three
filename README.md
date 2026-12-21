# Property B, Hypergraph $r$-Colourability, and Erdős Problem #901 in Lean 4

[![CI](https://github.com/matheusmonteiro15/property-b-three/actions/workflows/ci.yml/badge.svg)](https://github.com/matheusmonteiro15/property-b-three/actions/workflows/ci.yml)

A standalone Lean 4 / Mathlib formalization of the classical theory of **Property B**, the Property B number $m(n)$, general hypergraph $r$-colourability $m(n, r)$, and the known upper and lower bounds surrounding **Erdős Problem #901**, using the verbatim definitions from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/PropertyB.lean).

All proofs are 100% sorry-free, use no `native_decide`, depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, and are audited via `lake comparator` against [`Challenge.lean`](Challenge.lean) (34 headline theorems).

## Main formalized results

| Module | Formalized results |
|---|---|
| [`PropertyBThree/Basic.lean`](PropertyBThree/Basic.lean) | Exact value $m(3) = 7$ (`propertyBNumber_three_proof`), matching `PropertyBNumber.propertyBNumber_three` from `formal-conjectures`. |
| [`PropertyBThree/FanoUniqueness.lean`](PropertyBThree/FanoUniqueness.lean) | **Uniqueness of the Fano plane** (`fano_uniqueness_equiv`): every 3-uniform 7-edge hypergraph without Property B is isomorphic on its active vertices to $PG(2, 2)$. |
| [`PropertyBThree/ChromaticBridge.lean`](PropertyBThree/ChromaticBridge.lean) | Exact bridge to `formal-conjectures`'s `Hypergraph.minChromaticEdges`: `minChromaticEdges n 3 = (propertyBNumber n : ℕ∞)` for all $n \ge 2$, `minChromaticEdges 1 3 = ⊤`, and `minChromaticEdges 3 3 = 7`. |
| [`PropertyBThree/Erdos1963.lean`](PropertyBThree/Erdos1963.lean) | **Erdős (1963):** non-uniform bound $\sum_{e \in F} 2^{1 - |e|} < 1 \Rightarrow \text{Property B}$, uniform bound $m(n) \ge 2^{n - 1}$, minimum support $|V| \ge 2n - 1$, binomial upper bound $m(n) \le \binom{2n - 1}{n}$, and strict monotonicity $m(n) < m(n + 1)$. |
| [`PropertyBThree/Erdos1964.lean`](PropertyBThree/Erdos1964.lean) | **Erdős (1964):** universal bound $m(n) \le n^2 2^n$, exact asymptotic constant $m(n) \le (1 + \varepsilon)\frac{e \ln 2}{4} n^2 2^n$, and $m(n) = O(n^2 2^n)$. |
| [`PropertyBThree/SeymourFour.lean`](PropertyBThree/SeymourFour.lean) | Explicit 11-vertex, 23-edge Seymour (1974) / Toft (1975) hypergraph proving $m(4) \le 23$ and `minChromaticEdges 4 3 ≤ 23`. |
| [`PropertyBThree/PluharSchmidt.lean`](PropertyBThree/PluharSchmidt.lean) | **Pluhár (2009) & Schmidt (1964):** random-order greedy colouring proving $n\binom{2n - 1}{n} \le m(n)(m(n) - 1)$, $\frac{1}{2} n^{1/4} 2^n \le m(n)$, $\frac{n}{n + 4} 2^n < m(n)$, plus $m(4) \ge 13$ and $m(5) \ge 26$. |
| [`PropertyBThree/AbbottHanson.lean`](PropertyBThree/AbbottHanson.lean) | **Abbott–Moser (1964) & Abbott–Hanson (1969):** product recurrence $m(ab) \le m(a) m(b)^a$, odd and even recurrences, and structural upper bound $m(5) \le 51$. |
| [`PropertyBThree/SeymourMinEdges.lean`](PropertyBThree/SeymourMinEdges.lean) | **Seymour's Theorem (1974):** $|V| \le |E|$ for every minimally non-2-colourable finite hypergraph, proved via $\mathbb{Q}$-linear algebra (rank–nullity). |
| [`PropertyBThree/LovaszLocalLemma.lean`](PropertyBThree/LovaszLocalLemma.lean) | **Lovász Local Lemma & Erdős–Lovász (1975):** lopsided/asymmetric LLL, symmetric LLL ($ep(d + 1) \le 1$ and $4pd \le 1$), product-space independence, and local $r$-colourability / Property B conditions ($e(d + 1) \le r^{n - 1}$, $4d \le 2^{n - 1}$). |
| [`PropertyBThree/RadhakrishnanSrinivasan.lean`](PropertyBThree/RadhakrishnanSrinivasan.lean) | **Radhakrishnan–Srinivasan (2000)** via Cherkashin–Kozik's random greedy algorithm: for every $c < \sqrt{2}$, eventually $c\sqrt{n / \ln n}\, 2^{n - 1} < m(n)$, hence $m(n) = \Omega\!\left(2^n \sqrt{n / \ln n}\right)$. |
| [`PropertyBThree/CherkashinKozik.lean`](PropertyBThree/CherkashinKozik.lean) | **Cherkashin–Kozik (2015), Theorems 2 & 3:** bridge `minChromaticEdges n (r + 1) = (propertyBNumberR n r : ℕ∞)` and both global $m(n, r)$ and local $D(n, r)$ bounds $\Omega\!\left((n / \ln n)^{(r - 1) / r} r^n\right)$ for every fixed $r \ge 2$ (via Asymmetric LLL). |
| [`PropertyBThree/FourUniformReduction.lean`](PropertyBThree/FourUniformReduction.lean) | Balanced-split double counting, exact fixed-vertex values $m_{2n - 1}(n) = m_{2n}(n) = \binom{2n - 1}{n}$ (giving $m_7(4) = m_8(4) = 35$, $m_9(5) = m_{10}(5) = 126$, and $m_{11}(5), m_{12}(5) \ge 66$), unconditional upgrade to **$15 \le m(4) \le 23$** and **$26 \le m(5) \le 51$**, minimum vertex degree $\ge 2$, and structural search-space reduction for Östergård's $m(4) \ge 23$. |

## Repository layout (Palomar format)

- [`Challenge.lean`](Challenge.lean) — self-contained statement-only surface declaring the shared definitions and all 34 target theorems.
- [`PropertyBThree.lean`](PropertyBThree.lean) and [`PropertyBThree/`](PropertyBThree/) — complete sorry-free Lean 4 proofs.
- [`Solution.lean`](Solution.lean) — exports the proved solutions matching [`Challenge.lean`](Challenge.lean).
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
