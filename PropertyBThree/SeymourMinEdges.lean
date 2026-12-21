module

public import PropertyBThree.Erdos1963
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Seymour's Theorem (1974): $|E| \ge |V|$ for Minimally Non-2-Colourable Hypergraphs

This module formalizes Theorem 1 of P. D. Seymour, *"On the two-colouring of hypergraphs"*,
Quart. J. Math. Oxford (2) **25** (1974), 303–312:

> Every finite hypergraph $F$ (not necessarily uniform) that is **minimally** non-2-colourable
> (`¬ F.HasPropertyB`, and `(F.erase e).HasPropertyB` for every `e ∈ F`) has at least as many
> edges as active vertices:
> $$(F.\mathrm{biUnion}\ \mathrm{id}).\mathrm{card} \le F.\mathrm{card}.$$

## Proof outline
Assume for contradiction that $|F| < |V|$ where $V = F.\mathrm{biUnion}\ \mathrm{id}$.
Consider the $\mathbb{Q}$-linear incidence map
$$L : (V \to \mathbb{Q}) \to (F \to \mathbb{Q}), \qquad (L w)(e) = \sum_{x \in e} w(x).$$
Since $\dim_{\mathbb{Q}}(F \to \mathbb{Q}) = |F| < |V| = \dim_{\mathbb{Q}}(V \to \mathbb{Q})$,
rank-nullity yields a nonzero $w \in \ker L$. Let $e_0 \in F$ contain a vertex $v_0$ with
$w(v_0) \neq 0$, and let $F_0 = \{e \in F \mid \forall x \in e, w(x) = 0\} \subseteq F \setminus \{e_0\}$.
By minimality, $F \setminus \{e_0\}$ (and hence $F_0$) admits a proper $2$-colouring $g$.
Define $f(x) = 0$ if $w(x) > 0$, $f(x) = 1$ if $w(x) < 0$, and $f(x) = g(x)$ if $w(x) = 0$.
Every $e \in F_0$ is properly coloured by $g$, while every $e \notin F_0$ has a nonzero weight
summing to $0$, forcing both a strictly positive vertex (colour $0$) and a strictly negative
vertex (colour $1$). Thus $F$ has Property B, a contradiction.
-/

@[expose] public section

namespace PropertyBNumber

/-- **Seymour's Theorem (1974):** every minimally non-2-colourable finite hypergraph `F`
(not necessarily uniform) has at least as many edges as active vertices:
`(F.biUnion id).card ≤ F.card`. -/
theorem support_card_le_card_of_minimal_not_hasPropertyB {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hnoB : ¬ F.HasPropertyB)
    (hmin : ∀ e ∈ F, (F.erase e).HasPropertyB) :
    (F.biUnion id).card ≤ F.card := by
  classical
  set V : Finset α := F.biUnion id
  by_contra hlt
  have hcard_lt : F.card < V.card := by omega
  -- Define the ℚ-linear incidence map `(V → ℚ) →ₗ[ℚ] (F → ℚ)`.
  let L : (↥V → ℚ) →ₗ[ℚ] (↥F → ℚ) :=
    { toFun := fun w e =>
        ∑ x ∈ e.1.attach, w ⟨x.1, Finset.mem_biUnion.mpr ⟨e.1, e.2, x.2⟩⟩
      map_add' := fun w₁ w₂ => by
        funext e
        simp [Finset.sum_add_distrib]
      map_smul' := fun c w => by
        funext e
        simp [Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℚ (↥V → ℚ) = V.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have hcod : Module.finrank ℚ (↥F → ℚ) = F.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have hrange : Module.finrank ℚ (LinearMap.range L) ≤ F.card := by
      rw [← hcod]
      exact Submodule.finrank_le (LinearMap.range L)
    omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hsum_zero : ∀ (e : Finset α) (he : e ∈ F),
      ∑ x ∈ e.attach, w ⟨x.1, Finset.mem_biUnion.mpr ⟨e, he, x.2⟩⟩ = 0 := by
    intro e he
    have hLe : L w ⟨e, he⟩ = 0 := congr_fun (LinearMap.mem_ker.mp hw_mem) ⟨e, he⟩
    exact hLe
  have hex_nz : ∃ v₀ : ↥V, w v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw_ne (funext hall)
  obtain ⟨⟨v₀, hv₀V⟩, hwv₀⟩ := hex_nz
  obtain ⟨e₀, he₀, hv₀e₀⟩ := Finset.mem_biUnion.mp hv₀V
  obtain ⟨g, hg⟩ := hmin e₀ he₀
  -- Define `f`: positive weight ↦ 0, negative weight ↦ 1, zero weight (or outside V) ↦ g.
  let f : α → Fin 2 := fun x =>
    if hx : x ∈ V then
      if 0 < w ⟨x, hx⟩ then 0
      else if w ⟨x, hx⟩ < 0 then 1
      else g x
    else g x
  refine hnoB ⟨f, fun e he => ?_⟩
  by_cases hall0 : ∀ x : α, (hx : x ∈ e) → w ⟨x, Finset.mem_biUnion.mpr ⟨e, he, hx⟩⟩ = 0
  · have hee₀ : e ≠ e₀ := by
      rintro rfl
      exact hwv₀ (hall0 v₀ hv₀e₀)
    obtain ⟨x, hx, y, hy, hxy⟩ := hg e (Finset.mem_erase.mpr ⟨hee₀, he⟩)
    have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e, he, hx⟩
    have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨e, he, hy⟩
    have hwx : w ⟨x, hxV⟩ = 0 := hall0 x hx
    have hwy : w ⟨y, hyV⟩ = 0 := hall0 y hy
    refine ⟨x, hx, y, hy, ?_⟩
    simpa [f, hxV, hyV, hwx, hwy] using hxy
  · push Not at hall0
    obtain ⟨u, hue, hwu⟩ := hall0
    have hsum0 := hsum_zero e he
    -- Since `∑_{x ∈ e} w(x) = 0` and `w(u) ≠ 0`, `e` has both a strictly positive and a
    -- strictly negative vertex.
    have hex_pos : ∃ (x : α) (hx : x ∈ e),
        0 < w ⟨x, Finset.mem_biUnion.mpr ⟨e, he, hx⟩⟩ := by
      by_contra hno_pos
      push Not at hno_pos
      have hpos_neg_u : 0 < -w ⟨u, Finset.mem_biUnion.mpr ⟨e, he, hue⟩⟩ :=
        neg_pos.mpr (lt_of_le_of_ne (hno_pos u hue) hwu)
      have hgt0 : 0 < ∑ x ∈ e.attach, -w ⟨x.1, Finset.mem_biUnion.mpr ⟨e, he, x.2⟩⟩ :=
        Finset.sum_pos' (fun x _ => neg_nonneg.mpr (hno_pos x.1 x.2))
          ⟨⟨u, hue⟩, Finset.mem_attach _ _, hpos_neg_u⟩
      rw [Finset.sum_neg_distrib, hsum0, neg_zero] at hgt0
      exact lt_irrefl 0 hgt0
    have hex_neg : ∃ (y : α) (hy : y ∈ e),
        w ⟨y, Finset.mem_biUnion.mpr ⟨e, he, hy⟩⟩ < 0 := by
      by_contra hno_neg
      push Not at hno_neg
      have hpos_u : 0 < w ⟨u, Finset.mem_biUnion.mpr ⟨e, he, hue⟩⟩ :=
        lt_of_le_of_ne (hno_neg u hue) hwu.symm
      have hgt0 : 0 < ∑ x ∈ e.attach, w ⟨x.1, Finset.mem_biUnion.mpr ⟨e, he, x.2⟩⟩ :=
        Finset.sum_pos' (fun x _ => hno_neg x.1 x.2) ⟨⟨u, hue⟩, Finset.mem_attach _ _, hpos_u⟩
      linarith
    obtain ⟨x, hxe, hpos⟩ := hex_pos
    obtain ⟨y, hye, hneg⟩ := hex_neg
    have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e, he, hxe⟩
    have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨e, he, hye⟩
    have hfx : f x = 0 := by simp [f, hxV, hpos]
    have hfy : f y = 1 := by
      have hnot_pos : ¬ (0 < w ⟨y, hyV⟩) := not_lt.mpr (le_of_lt hneg)
      simp [f, hyV, hnot_pos, hneg]
    exact ⟨x, hxe, y, hye, by rw [hfx, hfy]; decide⟩

/-- Corollary: any `n`-uniform non-2-colourable family attaining the minimum edge count `m(n)`
is supported on at most `m(n)` active vertices. -/
theorem support_card_le_propertyBNumber_of_minimal {α : Type*} [DecidableEq α]
    {n : ℕ} {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hcard : F.card = propertyBNumber n) (hnoB : ¬ F.HasPropertyB) :
    (F.biUnion id).card ≤ propertyBNumber n := by
  rw [← hcard]
  refine support_card_le_card_of_minimal_not_hasPropertyB hnoB fun e he => ?_
  by_contra hno
  have hmem := card_mem_counterexampleSizes_of_not_hasPropertyB
    (fun e' he' => hunif e' (Finset.mem_of_mem_erase he')) hno
  have hle : propertyBNumber n ≤ (F.erase e).card := Nat.sInf_le hmem
  rw [Finset.card_erase_of_mem he, hcard] at hle
  have hpos : 0 < propertyBNumber n := by
    rw [← hcard]; exact Finset.card_pos.mpr ⟨e, he⟩
  omega

end PropertyBNumber
