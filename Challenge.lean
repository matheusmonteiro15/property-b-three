module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Asymptotic, Local, and Extremal Bounds for Hypergraph Colouring and Property B

This Challenge states 21 landmark theorems from extremal hypergraph colouring theory around
**Erdős Problem #901**, using the verbatim definitions from `google-deepmind/formal-conjectures`
(`Finset.HasPropertyB`, `PropertyBNumber.propertyBNumber`, `Hypergraph.minChromaticEdges`):

- **Radhakrishnan–Srinivasan (2000) & Cherkashin–Kozik (2015):** two-colour lower bound of
  order $\Omega(2^n \sqrt{n / \ln n})$ (asymptotic order established by Radhakrishnan–Srinivasan;
  constant improved by Cherkashin–Kozik; formalized here in the range $c < \sqrt{2}$ for
  $c \sqrt{n / \ln n}\, 2^{n - 1} < m(n)$), plus Cherkashin–Kozik's global $r$-colourability
  bound $m(n, r) = \Omega((n / \ln n)^{(r - 1) / r} r^n)$ and local edge-degree bound
  $D(n, r) = \Omega((n / \ln n)^{(r - 1) / r} r^n)$ via the Asymmetric Lovász Local Lemma.
- **Erdős (1963/1964), Pluhár (2009), Schmidt (1964), Erdős–Lovász (1975):**
  non-uniform and uniform lower bounds, exact asymptotic upper bound
  $m(n) \le (1 + o(1)) \frac{e \ln 2}{4} n^2 2^n$, random-order greedy lower bounds,
  and the finite Lovász Local Lemma with local Property B thresholds.
- **Extremal structure & constructive recurrences:** $m(3) = 7$ and Fano plane uniqueness,
  exact bridge to `Hypergraph.minChromaticEdges`, Seymour's theorem $|V| \le |E|$ (1974),
  Abbott–Moser (1964) and Abbott–Hanson (1969) recurrences, exact fixed-vertex numbers
  $m_{2n}(n) = \binom{2n - 1}{n}$, and combined bounds $15 \le m(4) \le 23$ and $26 \le m(5) \le 51$.
-/

@[expose] public section

open Filter Asymptotics

namespace Finset

/-- A family `F` of finite sets has **property B** if the ground set admits a `2`-colouring with
no monochromatic edge. -/
def HasPropertyB {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ f : α → Fin 2, ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

/-- Every edge in `H` has cardinality `r`. -/
def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

/-- A weak proper colouring assigns at least two distinct colours to every edge of `H`. -/
def IsProperHypergraphColoring {V : Type*} (H : Finset (Finset V)) {C : Type*} (c : V → C) :
    Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- `H` admits a weak proper colouring with `k` colours. -/
def HypergraphColorable {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

/-- The weak chromatic number of `H` is exactly `k`. -/
def HasHypergraphChromaticNumber {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end Finset

namespace Hypergraph

/-- Minimum number of edges of an `r`-uniform hypergraph with weak chromatic number `k`
(`⊤` if none exists). -/
noncomputable def minChromaticEdges (r k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞)

end Hypergraph

namespace PropertyBNumber

/-- An `n`-uniform finite set system that does not have Property B. -/
def IsCounterexample {m v : ℕ} (n : ℕ) (A : Fin m → Finset (Fin v)) : Prop :=
  (∀ i, (A i).card = n) ∧ ¬Finset.HasPropertyB (Finset.univ.image A)

/-- The possible edge counts of finite `n`-uniform hypergraphs without Property B. -/
def counterexampleSizes (n : ℕ) : Set ℕ :=
  {m | ∃ (v : ℕ) (A : Fin m → Finset (Fin v)), IsCounterexample n A}

/-- The Property B number `m(n)`: minimum number of edges of an `n`-uniform hypergraph without
Property B. -/
noncomputable def propertyBNumber (n : ℕ) : ℕ :=
  sInf (counterexampleSizes n)

/-- The canonical Fano plane `PG(2, 2)` on `Fin 7` via the difference set `{0, 1, 3} (mod 7)`. -/
def fanoPlane : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}

/-- Probability of a finite event `E` under a real-valued weight function `μ`. -/
def fprob {Ω : Type*} (μ : Ω → ℝ) (E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, μ ω

/-- The event that none of the bad events `A j` (`j ∈ S`) occurs. -/
noncomputable def avoidAll {Ω ι : Type*} [Fintype Ω]
    (A : ι → Finset Ω) (S : Finset ι) : Finset Ω := by
  classical
  exact Finset.univ.filter fun ω => ∀ j ∈ S, ω ∉ A j

/-- Edge counts of finite `n`-uniform hypergraphs that are not `r`-colourable. -/
def counterexampleSizesR (n r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (v : ℕ) (H : Finset (Finset (Fin v))),
    H.IsUniform n ∧ H.card = m ∧ ¬ H.HypergraphColorable r}

/-- Minimum number of edges `m(n, r)` of a finite `n`-uniform non-`r`-colourable hypergraph. -/
noncomputable def propertyBNumberR (n r : ℕ) : ℕ :=
  sInf (counterexampleSizesR n r)

/-- Achievable maximum edge-intersection degrees of `n`-uniform non-`r`-colourable hypergraphs. -/
def localCounterexampleDegrees (n r : ℕ) : Set ℕ :=
  {d : ℕ | ∃ (v : ℕ) (H : Finset (Finset (Fin v))),
    H.IsUniform n ∧ ¬ H.HypergraphColorable r ∧
    ∀ e ∈ H, ((H.erase e).filter fun e' => ¬ Disjoint e e').card ≤ d}

/-- Local edge-degree threshold `D(n, r)`: minimum maximum edge-intersection degree of a
non-`r`-colourable `n`-uniform hypergraph. -/
noncomputable def localColorabilityNumber (n r : ℕ) : ℕ :=
  sInf (localCounterexampleDegrees n r)

/-- Edge counts of `n`-uniform hypergraphs on `Fin v` lacking Property B. -/
def fixedVertexCounterexampleSizes (v n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : Finset (Finset (Fin v)), H.IsUniform n ∧ H.card = m ∧ ¬ H.HasPropertyB}

/-- Fixed-vertex Property B number `m_v(n)`. -/
noncomputable def fixedVertexPropertyBNumber (v n : ℕ) : ℕ :=
  sInf (fixedVertexCounterexampleSizes v n)

/-- **Erdős (1963) / `formal-conjectures` target:** the third Property B number is `m(3) = 7`. -/
theorem propertyBNumber_three : propertyBNumber 3 = 7 := by sorry

/-- **Uniqueness of the Fano plane:** every `3`-uniform `7`-edge hypergraph without Property B is
isomorphic on its active vertex set `F.biUnion id` to `fanoPlane`. -/
theorem fano_uniqueness_equiv {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hF : F.card = 7) (h3 : ∀ e ∈ F, e.card = 3) (hB : ¬ F.HasPropertyB) :
    ∃ e : Fin 7 ≃ ↥(F.biUnion id),
      F = fanoPlane.image (fun L => L.image (fun i => (e i).1)) := by sorry

/-- **Chromatic-number bridge (`r = 2`):** `Hypergraph.minChromaticEdges n 3 = m(n)` for `n ≥ 2`. -/
theorem minChromaticEdges_three_eq_propertyBNumber {n : ℕ} (hn : 2 ≤ n) :
    Hypergraph.minChromaticEdges n 3 = (propertyBNumber n : ℕ∞) := by sorry

/-- **Chromatic-number bridge (general `r`):** `minChromaticEdges n (r + 1) = m(n, r)` for
`n ≥ 2`, `r ≥ 1`. -/
theorem minChromaticEdges_succ_eq_propertyBNumberR {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    Hypergraph.minChromaticEdges n (r + 1) = (propertyBNumberR n r : ℕ∞) := by sorry

/-- **Erdős (1963), non-uniform:** `∑ e ∈ F, 2 ^ (1 - |e|) < 1` implies `F` has Property B. -/
theorem hasPropertyB_of_sum_lt_one {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hsum : ∑ e ∈ F, (2 : ℝ) ^ (1 - (e.card : ℤ)) < 1) : F.HasPropertyB := by sorry

/-- **Erdős (1963), uniform:** `2 ^ (n - 1) ≤ m(n)` for all `n ≥ 1`. -/
theorem two_pow_pred_le_propertyBNumber {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ propertyBNumber n := by sorry

/-- **Strict monotonicity:** `m(n) < m(n + 1)` for all `n ≥ 1`. -/
theorem propertyBNumber_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    propertyBNumber n < propertyBNumber (n + 1) := by sorry

/-- **Erdős (1964) asymptotic upper bound:** for every `ε > 0`, eventually
`m(n) ≤ (1 + ε) * (e * ln 2 / 4) * n ^ 2 * 2 ^ n`. -/
theorem propertyBNumber_le_erdos1964_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (propertyBNumber n : ℝ) ≤
        (1 + ε) * (Real.exp 1 * Real.log 2 / 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by sorry

/-- **Pluhár (2009):** `(1 / 2) * n ^ (1 / 4) * 2 ^ n ≤ m(n)` for all `n ≥ 1`. -/
theorem pluhar_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ n ≤ (propertyBNumber n : ℝ) := by sorry

/-- **Schmidt (1964):** `(n / (n + 4)) * 2 ^ n < m(n)` for all `n ≥ 1`. -/
theorem schmidt_1964_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 4)) * (2 : ℝ) ^ n < (propertyBNumber n : ℝ) := by sorry

/-- **Abbott–Moser (1964) product recurrence:** `m(a * b) ≤ m(a) * m(b) ^ a` for `a, b ≥ 1`. -/
theorem propertyBNumber_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    propertyBNumber (a * b) ≤ propertyBNumber a * (propertyBNumber b) ^ a := by sorry

/-- **Abbott–Hanson (1969) odd recurrence:** `m(2k + 3) ≤ (2k + 3) * m(2k + 1) + 2 ^ (2k + 2)`. -/
theorem propertyBNumber_odd_recurrence (k : ℕ) :
    propertyBNumber (2 * k + 3) ≤
      (2 * k + 3) * propertyBNumber (2 * k + 1) + 2 ^ (2 * k + 2) := by sorry

/-- **Seymour's Theorem (1974):** every minimally non-2-colourable finite hypergraph has at least
as many edges as active vertices (`|V| ≤ |E|`). -/
theorem support_card_le_card_of_minimal_not_hasPropertyB {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hnoB : ¬ F.HasPropertyB)
    (hmin : ∀ e ∈ F, (F.erase e).HasPropertyB) :
    (F.biUnion id).card ≤ F.card := by sorry

/-- **Asymmetric Lovász Local Lemma** on arbitrary finite probability spaces. -/
theorem lovasz_local_lemma_asymmetric {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {I : Finset ι} {A : ι → Finset Ω} {Γ : ι → Finset ι} {x : ι → ℝ}
    (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i < 1) (hΓ : ∀ i ∈ I, Γ i ⊆ I)
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      fprob μ (A i ∩ avoidAll A T) = fprob μ (A i) * fprob μ (avoidAll A T))
    (hbound : ∀ i ∈ I, fprob μ (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ A i := by sorry

/-- **Erdős–Lovász (1975) local Property B condition:** if every edge of an `n`-uniform hypergraph
intersects at most `d` other edges and `e * (d + 1) ≤ 2 ^ (n - 1)`, then `F` has Property B. -/
theorem hasPropertyB_of_edge_inter_le_exp {α : Type*} [DecidableEq α] {n d : ℕ} (hn : 1 ≤ n)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hdeg : ∀ e ∈ F, ((F.erase e).filter fun e' => ¬ Disjoint e e').card ≤ d)
    (hcond : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ (n - 1)) : F.HasPropertyB := by sorry

/-- **Two-colour asymptotic lower bound (asymptotic order: Radhakrishnan–Srinivasan 2000;
improved constant: Cherkashin–Kozik 2015):** formalized here in the range `c < √2`, showing
eventually `c * √(n / ln n) * 2 ^ (n - 1) < m(n)`. -/
theorem radhakrishnan_srinivasan_sharp {c : ℝ} (hc : c < Real.sqrt 2) :
    ∀ᶠ n : ℕ in atTop,
      c * Real.sqrt ((n : ℝ) / Real.log n) * (2 : ℝ) ^ (n - 1) < (propertyBNumber n : ℝ) := by
  sorry

/-- **Cherkashin–Kozik (2015, Theorem 2):** for every fixed `r ≥ 2`,
`m(n, r) = Ω((n / ln n) ^ ((r - 1) / r) * r ^ n)`. -/
theorem cherkashin_kozik_rColor_isBigO {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n)
      =O[atTop] (fun n : ℕ => (propertyBNumberR n r : ℝ)) := by sorry

/-- **Cherkashin–Kozik (2015, Theorem 3):** for every fixed `r ≥ 2`, the local edge-degree
threshold satisfies `D(n, r) = Ω((n / ln n) ^ ((r - 1) / r) * r ^ n)`. -/
theorem cherkashin_kozik_local_isBigO {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n)
      =O[atTop] (fun n : ℕ => (localColorabilityNumber n r : ℝ)) := by sorry

/-- **Exact fixed-vertex formula:** `m_{2n}(n) = C(2n - 1, n)` for all `n ≥ 1`
(in particular `m_8(4) = 35` and `m_10(5) = 126`). -/
theorem fixedVertexPropertyBNumber_two_mul {n : ℕ} (hn : 1 ≤ n) :
    fixedVertexPropertyBNumber (2 * n) n = (2 * n - 1).choose n := by sorry

/-- **Combined bounds for `n = 4`:** `15 ≤ m(4) ≤ 23` (Seymour–Toft 1974 upper bound;
Seymour's theorem + balanced-split double counting lower bound). -/
theorem propertyBNumber_four_bounds : 15 ≤ propertyBNumber 4 ∧ propertyBNumber 4 ≤ 23 := by sorry

/-- **Combined bounds for `n = 5`:** `26 ≤ m(5) ≤ 51` (Pluhár lower bound; Abbott–Hanson 1969
upper bound). -/
theorem propertyBNumber_five_bounds : 26 ≤ propertyBNumber 5 ∧ propertyBNumber 5 ≤ 51 := by sorry

end PropertyBNumber
