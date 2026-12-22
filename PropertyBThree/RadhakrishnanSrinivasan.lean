module

public import PropertyBThree.LovaszLocalLemma
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Random Greedy $r$-Colouring and the Two-Colour Lower Bound

This module formalizes the discrete birth-time random greedy $r$-colouring algorithm of
Pluhár (2009) and Cherkashin–Kozik (2015) (`arXiv:1310.1368`), and derives the improved-constant
two-colour lower bound on $m(n)$ (whose asymptotic order $\Omega(2^n \sqrt{n / \ln n})$ was
established by Radhakrishnan–Srinivasan (2000) and whose constant was improved by
Cherkashin–Kozik (2015)):

- **Lexicographic birth-time ordering (`lexRank`) and greedy $r$-colouring (`greedyColorR`):**
  for any birth-time assignment `t : Fin v → Fin M` (`M ≥ 1`), breaking ties deterministically by
  vertex index yields an injective rank `lexRank t : Fin v → ℕ`. Processing vertices in increasing
  order of `lexRank t` assigns the smallest colour in `Fin r` that does not complete a
  monochromatic edge (defaulting to `r - 1`).
- **Conflicting $r$-chain extraction (`exists_conflicting_rChain_of_not_proper`):**
  if `greedyColorR` is not a proper $r$-colouring of `F`, then `F` contains an $r$-chain
  `(f₀, ..., f_{r-1})` with unique joints `x₀, ..., x_{r-2}` such that `x_i` is the
  `lexRank`-maximum of `f_i` and `lexRank`-minimum of `f_{i+1}`, and `Disjoint (f i) (f j)` for
  `|i - j| ≥ 2`.
- **Cherkashin–Kozik finite criterion for Property B (`hasPropertyB_of_ck_two`):**
  for all `n ≥ 2`, `p ∈ (0, 1)`, and `k > 0`, if `k * (1 - p) ^ n + k ^ 2 * p < 1`, then every
  `n`-uniform hypergraph with at most `k * 2 ^ (n - 1)` edges has Property B.
- **Two-colour lower bound in the range `c < √2` (`radhakrishnan_srinivasan_sharp`):**
  for every `c < Real.sqrt 2`, eventually
  $$c \sqrt{\frac{n}{\ln n}} 2^{n - 1} < m(n)$$
  (asymptotic order: Radhakrishnan–Srinivasan 2000; improved constant: Cherkashin–Kozik 2015).
- **Asymptotic bound (`radhakrishnan_srinivasan_isBigO`):**
  $$m(n) = \Omega\!\left(2^n \sqrt{\frac{n}{\ln n}}\right).$$
-/

@[expose] public section

open Filter Asymptotics

namespace PropertyBNumber

/-! ### Lexicographic Birth-Time Rank and Greedy $r$-Colouring -/

/-- Injectively rank vertices `Fin v` by birth time `t : Fin v → Fin M` with deterministic
tie-breaking by vertex index: `lexRank t x = (t x).val * v + x.val`. -/
def lexRank {v M : ℕ} (t : Fin v → Fin M) (x : Fin v) : ℕ :=
  (t x).val * v + x.val

theorem lexRank_injective {v M : ℕ} (t : Fin v → Fin M) : Function.Injective (lexRank t) := by
  intro x y hxy
  unfold lexRank at hxy
  have htx : (t x).val = (t y).val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((t x).val + 1) * v ≤ (t y).val * v := Nat.mul_le_mul_right v hlt
      have hx := x.isLt
      nlinarith
    · have : ((t y).val + 1) * v ≤ (t x).val * v := Nat.mul_le_mul_right v hgt
      have hy := y.isLt
      nlinarith
  have hv : x.val = y.val := by nlinarith
  exact Fin.ext hv

theorem birthTime_le_of_lexRank_le {v M : ℕ} {t : Fin v → Fin M} {x y : Fin v}
    (h : lexRank t x ≤ lexRank t y) : (t x).val ≤ (t y).val := by
  unfold lexRank at h
  by_contra hgt
  have hlt : (t y).val + 1 ≤ (t x).val := by omega
  have hmul : ((t y).val + 1) * v ≤ (t x).val * v := Nat.mul_le_mul_right v hlt
  have hy := y.isLt
  nlinarith

/-- Well-foundedness of the strict lexicographic birth-time order on `Fin v`. -/
theorem lexRank_wf {v M : ℕ} (t : Fin v → Fin M) :
    WellFounded (fun y x : Fin v => lexRank t y < lexRank t x) :=
  InvImage.wf (lexRank t) Nat.lt_wfRel.wf

/-- Greedy `r`-colouring along the lexicographic birth-time order `lexRank t`:
at vertex `x`, pick the smallest colour `c : Fin r` that does not make any edge `e ∈ F` with
`lexRank`-maximum `x` monochromatic in `c`; if no colour is available, assign `r - 1`. -/
noncomputable def greedyColorR {v M r : ℕ} (F : Finset (Finset (Fin v))) (hr : 1 ≤ r)
    (t : Fin v → Fin M) : Fin v → Fin r :=
  WellFounded.fix (lexRank_wf t) fun x rec => by
    classical
    let avail : Finset (Fin r) :=
      Finset.univ.filter fun c : Fin r =>
        ∀ e ∈ F, x ∈ e → (∀ y ∈ e, lexRank t y ≤ lexRank t x) →
          ∃ (y : Fin v) (hy : y ∈ e) (hlt : lexRank t y < lexRank t x), rec y hlt ≠ c
    exact if h : avail.Nonempty then avail.min' h else ⟨r - 1, by omega⟩

/-- Unfolding equation for `greedyColorR` at vertex `x`. -/
theorem greedyColorR_eq {v M r : ℕ} (F : Finset (Finset (Fin v))) (hr : 1 ≤ r)
    (t : Fin v → Fin M) (x : Fin v) :
    greedyColorR F hr t x =
      (by
        classical
        let avail : Finset (Fin r) :=
          Finset.univ.filter fun c : Fin r =>
            ∀ e ∈ F, x ∈ e → (∀ y ∈ e, lexRank t y ≤ lexRank t x) →
              ∃ y ∈ e, lexRank t y < lexRank t x ∧ greedyColorR F hr t y ≠ c
        exact if h : avail.Nonempty then avail.min' h else ⟨r - 1, by omega⟩) := by
  classical
  conv_lhs => unfold greedyColorR
  rw [WellFounded.fix_eq]
  dsimp only
  have hav : ∀ (P Q : Fin r → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ c, P c ↔ Q c) →
      (if h : (Finset.univ.filter P).Nonempty then (Finset.univ.filter P).min' h
        else ⟨r - 1, by omega⟩) =
      (if h : (Finset.univ.filter Q).Nonempty then (Finset.univ.filter Q).min' h
        else ⟨r - 1, by omega⟩) := by
    intro P Q _ _ hPQ
    have hEq : Finset.univ.filter P = Finset.univ.filter Q := by
      ext c; simp [hPQ c]
    simp_rw [hEq]
  refine hav _ _ fun c => ?_
  constructor <;> intro h e he hxe hmax
  · obtain ⟨y, hye, hlt, hne⟩ := h e he hxe hmax
    exact ⟨y, hye, hlt, hne⟩
  · obtain ⟨y, hye, hlt, hne⟩ := h e he hxe hmax
    exact ⟨y, hye, hlt, hne⟩

/-- If `c < greedyColorR F hr t x`, then colour `c` was blocked at `x`: there exists an edge
`e ∈ F` whose `lexRank`-maximum is `x` and all other vertices of `e` receive colour `c`. -/
theorem exists_blocking_edge_of_lt_greedyColorR {v M r : ℕ} {F : Finset (Finset (Fin v))}
    (hr : 1 ≤ r) (t : Fin v → Fin M) {x : Fin v} {c : Fin r}
    (hc : c < greedyColorR F hr t x) :
    ∃ e ∈ F, x ∈ e ∧ (∀ y ∈ e, lexRank t y ≤ lexRank t x) ∧
      (∀ y ∈ e, y ≠ x → greedyColorR F hr t y = c) := by
  classical
  let avail : Finset (Fin r) :=
    Finset.univ.filter fun c' : Fin r =>
      ∀ e ∈ F, x ∈ e → (∀ y ∈ e, lexRank t y ≤ lexRank t x) →
        ∃ y ∈ e, lexRank t y < lexRank t x ∧ greedyColorR F hr t y ≠ c'
  have hgx : greedyColorR F hr t x =
      if h : avail.Nonempty then avail.min' h else ⟨r - 1, by omega⟩ :=
    greedyColorR_eq F hr t x
  have hc_not_avail : c ∉ avail := by
    intro hcA
    have hne : avail.Nonempty := ⟨c, hcA⟩
    rw [hgx, dite_eq_left hne] at hc
    exact not_lt_of_ge (Finset.min'_le avail c hcA) hc
  simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hc_not_avail
  push Not at hc_not_avail
  obtain ⟨e, heF, hxe, hmax, hcol⟩ := hc_not_avail
  refine ⟨e, heF, hxe, hmax, fun y hye hyx => ?_⟩
  have hlt : lexRank t y < lexRank t x :=
    lt_of_le_of_ne (hmax y hye) fun heq => hyx (lexRank_injective t heq)
  exact hcol y hye hlt

/-- Every monochromatic edge under `greedyColorR` receives the last colour `r - 1`. -/
theorem greedyColorR_eq_last_of_monochromatic {v M r : ℕ} {F : Finset (Finset (Fin v))}
    (hr : 1 ≤ r) (t : Fin v → Fin M) {e : Finset (Fin v)} (heF : e ∈ F)
    (hne : e.Nonempty) {c₀ : Fin r} (hmono : ∀ u ∈ e, greedyColorR F hr t u = c₀) :
    c₀ = ⟨r - 1, by omega⟩ := by
  classical
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image e (lexRank t) hne
  let avail : Finset (Fin r) :=
    Finset.univ.filter fun c' : Fin r =>
      ∀ f ∈ F, z ∈ f → (∀ y ∈ f, lexRank t y ≤ lexRank t z) →
        ∃ y ∈ f, lexRank t y < lexRank t z ∧ greedyColorR F hr t y ≠ c'
  have hgz : greedyColorR F hr t z =
      if h : avail.Nonempty then avail.min' h else ⟨r - 1, by omega⟩ :=
    greedyColorR_eq F hr t z
  have hc₀_not_avail : c₀ ∉ avail := by
    intro hcA
    simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hcA
    obtain ⟨y, hy, -, hne_col⟩ := hcA e heF hz hmax
    exact hne_col (hmono y hy)
  have hnot_ne : ¬ avail.Nonempty := by
    intro hneA
    have hmin_eq : avail.min' hneA = c₀ := by
      have := hmono z hz
      rw [hgz, dite_eq_left hneA] at this
      exact this
    exact hc₀_not_avail (hmin_eq ▸ Finset.min'_mem avail hneA)
  have hz_eq := hmono z hz
  rw [hgz, dite_eq_right hnot_ne] at hz_eq
  exact hz_eq.symm

/-! ### Conflicting $r$-Chains -/

/-- A sequence of `r` edges `f : Fin r → Finset (Fin v)` in `F` forms an **`r`-chain** if
consecutive edges share exactly one vertex and non-consecutive edges are disjoint. -/
def IsRChain {v r : ℕ} (F : Finset (Finset (Fin v))) (f : Fin r → Finset (Fin v)) : Prop :=
  (∀ i : Fin r, f i ∈ F) ∧
  (∀ i : Fin (r - 1), (f ⟨i.1, by omega⟩ ∩ f ⟨i.1 + 1, by omega⟩).card = 1) ∧
  (∀ i j : Fin r, i.1 + 2 ≤ j.1 → Disjoint (f i) (f j))

/-- An `r`-chain `f` is **conflicting** under `t` if for every `i < r - 1`, the unique joint
vertex `x ∈ f i ∩ f (i + 1)` is the `lexRank`-maximum of `f i` and the `lexRank`-minimum of
`f (i + 1)`. -/
def IsConflictingRChain {v M r : ℕ} (F : Finset (Finset (Fin v))) (t : Fin v → Fin M)
    (f : Fin r → Finset (Fin v)) : Prop :=
  IsRChain F f ∧
  ∀ i : Fin (r - 1), ∃ x : Fin v,
    f ⟨i.1, by omega⟩ ∩ f ⟨i.1 + 1, by omega⟩ = {x} ∧
    (∀ u ∈ f ⟨i.1, by omega⟩, lexRank t u ≤ lexRank t x) ∧
    (∀ w ∈ f ⟨i.1 + 1, by omega⟩, lexRank t x ≤ lexRank t w)

/-- Clean inductive prefix construction for a conflicting chain ending at a monochromatic edge
whose `lexRank`-minimum has colour `k` under `greedyColorR`. -/
private theorem exists_chain_prefix_clean {v M r : ℕ} {F : Finset (Finset (Fin v))}
    (hr : 1 ≤ r) (h2 : ∀ e ∈ F, 2 ≤ e.card) (t : Fin v → Fin M) :
    ∀ k : ℕ, (hk : k < r) →
      ∀ f_top ∈ F,
      (∀ z ∈ f_top, (∀ w ∈ f_top, lexRank t z ≤ lexRank t w) → greedyColorR F hr t z = ⟨k, hk⟩) →
      ∃ (f : Fin (k + 1) → Finset (Fin v)) (x : Fin k → Fin v),
        f ⟨k, Nat.lt_succ_self k⟩ = f_top ∧
        (∀ i : Fin (k + 1), f i ∈ F) ∧
        (∀ i : Fin k, x i ∈ f ⟨i.1, by omega⟩ ∧ x i ∈ f ⟨i.1 + 1, by omega⟩) ∧
        (∀ i : Fin k, ∀ u ∈ f ⟨i.1, by omega⟩, lexRank t u ≤ lexRank t (x i)) ∧
        (∀ i : Fin k, ∀ w ∈ f ⟨i.1 + 1, by omega⟩, lexRank t (x i) ≤ lexRank t w) := by
  intro k
  induction k with
  | zero =>
      intro _ f_top hf_top _
      refine ⟨fun _ => f_top, fun i => Fin.elim0 i, rfl, fun _ => hf_top,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
      intro hms f_top hf_top hmin_col
      have hne_top : f_top.Nonempty := Finset.card_pos.mp (by have := h2 f_top hf_top; omega)
      obtain ⟨x_m, hx_m_mem, hx_m_min⟩ := Finset.exists_min_image f_top (lexRank t) hne_top
      have hgxm : greedyColorR F hr t x_m = ⟨m + 1, hms⟩ := hmin_col x_m hx_m_mem hx_m_min
      have hlt_col : (⟨m, by omega⟩ : Fin r) < greedyColorR F hr t x_m := by
        rw [hgxm]
        exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
      obtain ⟨f_m, hf_mF, hx_m_fm, hmax_fm, hcol_fm⟩ :=
        exists_blocking_edge_of_lt_greedyColorR hr t hlt_col
      have hmin_fm : ∀ z ∈ f_m, (∀ w ∈ f_m, lexRank t z ≤ lexRank t w) →
          greedyColorR F hr t z = ⟨m, by omega⟩ := by
        intro z hzf hzmin
        have hzx : z ≠ x_m := by
          intro heq
          subst heq
          have hcard : 1 < f_m.card := by have := h2 f_m hf_mF; omega
          obtain ⟨w, hwf, hwx⟩ := Finset.exists_mem_ne hcard z
          have hle1 : lexRank t z ≤ lexRank t w := hzmin w hwf
          have hle2 : lexRank t w ≤ lexRank t z := hmax_fm w hwf
          exact hwx (lexRank_injective t (le_antisymm hle2 hle1))
        exact hcol_fm z hzf hzx
      obtain ⟨f', x', hf'_top, hf'F, hx'mem, hx'max, hx'min⟩ :=
        ih (by omega) f_m hf_mF hmin_fm
      let f : Fin (m + 2) → Finset (Fin v) := fun i =>
        if hi : i.1 < m + 1 then f' ⟨i.1, hi⟩ else f_top
      let x : Fin (m + 1) → Fin v := fun i =>
        if hi : i.1 < m then x' ⟨i.1, hi⟩ else x_m
      refine ⟨f, x, ?_, ?_, ?_, ?_, ?_⟩
      · simp [f]
      · intro i
        by_cases hi : i.1 < m + 1
        · simp only [f, hi, ↓reduceDIte]; exact hf'F ⟨i.1, hi⟩
        · simp only [f, hi, ↓reduceDIte]; exact hf_top
      · intro i
        by_cases hi : i.1 < m
        · have hi1 : i.1 < m + 1 := by omega
          have hi2 : i.1 + 1 < m + 1 := by omega
          simp only [f, x, hi, hi1, hi2, ↓reduceDIte]
          exact hx'mem ⟨i.1, hi⟩
        · have him : i.1 = m := by omega
          have hi1 : i.1 < m + 1 := by omega
          have hi2 : ¬ (i.1 + 1 < m + 1) := by omega
          simp only [f, x, hi, hi1, hi2, ↓reduceDIte]
          have hf_eq : f' ⟨i.1, hi1⟩ = f_m := by
            convert hf'_top using 2
            exact Fin.ext him
          rw [hf_eq]
          exact ⟨hx_m_fm, hx_m_mem⟩
      · intro i u hu
        by_cases hi : i.1 < m
        · have hi1 : i.1 < m + 1 := by omega
          simp only [f, x, hi, hi1, ↓reduceDIte] at hu ⊢
          exact hx'max ⟨i.1, hi⟩ u hu
        · have him : i.1 = m := by omega
          have hi1 : i.1 < m + 1 := by omega
          simp only [f, x, hi, hi1, ↓reduceDIte] at hu ⊢
          have hf_eq : f' ⟨i.1, hi1⟩ = f_m := by
            convert hf'_top using 2
            exact Fin.ext him
          rw [hf_eq] at hu
          exact hmax_fm u hu
      · intro i w hw
        by_cases hi : i.1 < m
        · have hi2 : i.1 + 1 < m + 1 := by omega
          simp only [f, x, hi, hi2, ↓reduceDIte] at hw ⊢
          exact hx'min ⟨i.1, hi⟩ w hw
        · have hi2 : ¬ (i.1 + 1 < m + 1) := by omega
          simp only [f, x, hi, hi2, ↓reduceDIte] at hw ⊢
          exact hx_m_min w hw

/-- **Core greedy colouring theorem:** if `greedyColorR F hr t` is NOT a proper `r`-colouring of
`F` (where every edge has size `≥ 2`), then there exists a conflicting `r`-chain in `F` under `t`. -/
theorem exists_conflicting_rChain_of_not_proper {v M r : ℕ} {F : Finset (Finset (Fin v))}
    (hr : 1 ≤ r) (h2 : ∀ e ∈ F, 2 ≤ e.card) (t : Fin v → Fin M)
    (hnot : ¬ F.IsProperHypergraphColoring (greedyColorR F hr t)) :
    ∃ f : Fin r → Finset (Fin v), IsConflictingRChain F t f := by
  classical
  simp only [Finset.IsProperHypergraphColoring] at hnot
  push Not at hnot
  obtain ⟨e₀, he₀F, hmono₀⟩ := hnot
  have hne₀ : e₀.Nonempty := Finset.card_pos.mp (by have := h2 e₀ he₀F; omega)
  obtain ⟨u₀, hu₀⟩ := hne₀
  have hmono : ∀ u ∈ e₀, greedyColorR F hr t u = greedyColorR F hr t u₀ :=
    fun u hu => hmono₀ u hu u₀ hu₀
  have hlast : greedyColorR F hr t u₀ = ⟨r - 1, by omega⟩ :=
    greedyColorR_eq_last_of_monochromatic hr t he₀F ⟨u₀, hu₀⟩ hmono
  have hmin_col : ∀ z ∈ e₀, (∀ w ∈ e₀, lexRank t z ≤ lexRank t w) →
      greedyColorR F hr t z = ⟨r - 1, by omega⟩ :=
    fun z hz _ => (hmono z hz).trans hlast
  obtain ⟨f₀, x, -, hfF, hxmem, hxmax, hxmin⟩ :=
    exists_chain_prefix_clean hr h2 t (r - 1) (by omega) e₀ he₀F hmin_col
  have hr_eq : (r - 1) + 1 = r := by omega
  let f : Fin r → Finset (Fin v) := fun i => f₀ ⟨i.1, by omega⟩
  -- Strictly increasing `lexRank` of joints `x i`:
  have hx_strict : ∀ i j : Fin (r - 1), i.1 < j.1 → lexRank t (x i) < lexRank t (x j) := by
    have hstep : ∀ (m : ℕ) (hm : m + 1 < r - 1),
        lexRank t (x ⟨m, by omega⟩) < lexRank t (x ⟨m + 1, hm⟩) := by
      intro m hm
      have hle : lexRank t (x ⟨m, by omega⟩) ≤ lexRank t (x ⟨m + 1, hm⟩) :=
        hxmin ⟨m, by omega⟩ (x ⟨m + 1, hm⟩) (hxmem ⟨m + 1, hm⟩).1
      have hne : x ⟨m, by omega⟩ ≠ x ⟨m + 1, hm⟩ := by
        intro heq
        have hcard : 1 < (f₀ ⟨m + 1, by omega⟩).card := by
          have := h2 _ (hfF ⟨m + 1, by omega⟩); omega
        obtain ⟨w, hwf, hwx⟩ := Finset.exists_mem_ne hcard (x ⟨m, by omega⟩)
        have h1 : lexRank t (x ⟨m, by omega⟩) ≤ lexRank t w := hxmin ⟨m, by omega⟩ w hwf
        have h2' : lexRank t w ≤ lexRank t (x ⟨m + 1, hm⟩) := hxmax ⟨m + 1, hm⟩ w hwf
        rw [← heq] at h2'
        exact hwx (lexRank_injective t (le_antisymm h2' h1))
      exact lt_of_le_of_ne hle fun hEq => hne (lexRank_injective t hEq)
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing j with
    | zero =>
        have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hj]
        exact hstep i.1 (by omega)
    | succ d ih =>
        have hmid : i.1 + 1 + d < r - 1 := by omega
        have h1 := ih ⟨i.1 + 1 + d, hmid⟩ (by dsimp only; omega) (by dsimp only; omega)
        have h2' := hstep (i.1 + 1 + d) (by omega)
        have hj : j = ⟨i.1 + 1 + d + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj]
        exact lt_trans h1 h2'
  have hinter_eq : ∀ i : Fin (r - 1), f ⟨i.1, by omega⟩ ∩ f ⟨i.1 + 1, by omega⟩ = {x i} := by
    intro i
    ext u
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hu1, hu2⟩
      have h1 : lexRank t u ≤ lexRank t (x i) := hxmax i u hu1
      have h2' : lexRank t (x i) ≤ lexRank t u := hxmin i u hu2
      exact lexRank_injective t (le_antisymm h1 h2')
    · rintro rfl
      exact hxmem i
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; exact hfF ⟨i.1, by omega⟩
  · intro i
    rw [hinter_eq i, Finset.card_singleton]
  · intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    have h1 : lexRank t u ≤ lexRank t (x ⟨i.1, by omega⟩) := hxmax ⟨i.1, by omega⟩ u hui
    have h2' : lexRank t (x ⟨j.1 - 1, by omega⟩) ≤ lexRank t u := by
      have hmin_j := hxmin ⟨j.1 - 1, by omega⟩ u
      have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin (r - 1 + 1)) = ⟨j.1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hmin_j
      exact hmin_j huj
    have hlt := hx_strict ⟨i.1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by dsimp only; omega)
    omega
  · intro i
    exact ⟨x i, hinter_eq i, hxmax i, hxmin i⟩

/-- Specialization for `r = 2`: if `greedyColorR F _ t` is not a proper `2`-colouring, then there
exists a conflicting pair `(e, f)` of edges in `F` sharing a unique vertex `x` which is the
`lexRank`-maximum of `e` and `lexRank`-minimum of `f`. -/
theorem exists_conflicting_pair_of_not_proper {v M : ℕ} {F : Finset (Finset (Fin v))}
    (h2 : ∀ e ∈ F, 2 ≤ e.card) (t : Fin v → Fin M)
    (hnot : ¬ F.IsProperHypergraphColoring (greedyColorR F (r := 2) (by decide) t)) :
    ∃ e ∈ F, ∃ f ∈ F, ∃ x : Fin v,
      e ∩ f = {x} ∧ (∀ u ∈ e, (t u).val ≤ (t x).val) ∧ (∀ w ∈ f, (t x).val ≤ (t w).val) := by
  obtain ⟨chain, hR, hconf⟩ := exists_conflicting_rChain_of_not_proper (r := 2) (by decide) h2 t hnot
  obtain ⟨x, hinter, hmax, hmin⟩ := hconf ⟨0, by decide⟩
  exact ⟨chain ⟨0, by decide⟩, hR.1 ⟨0, by decide⟩, chain ⟨1, by decide⟩, hR.1 ⟨1, by decide⟩,
    x, hinter, fun u hu => birthTime_le_of_lexRank_le (hmax u hu),
    fun w hw => birthTime_le_of_lexRank_le (hmin w hw)⟩

/-! ### Part 1: Radhakrishnan–Srinivasan (2000) via Cherkashin–Kozik (2015) -/

/-- Counting vertices of an `n`-subset falling into `[0, a)`: at most `a ^ n * M ^ (v - n)`
assignments `t : Fin v → Fin M`. -/
private theorem card_all_lt_le {v M a n : ℕ} (e : Finset (Fin v)) (he : e.card = n) :
    (Finset.univ.filter fun t : Fin v → Fin M => ∀ u ∈ e, (t u).val < a).card ≤
      a ^ n * M ^ (v - n) := by
  classical
  set E : Finset (Fin v → Fin M) :=
    Finset.univ.filter fun t : Fin v → Fin M => ∀ u ∈ e, (t u).val < a
  by_cases ha : a = 0
  · subst ha
    by_cases hn : n = 0
    · subst hn
      have hcard_univ : E.card ≤ M ^ v := by
        calc E.card ≤ (Finset.univ : Finset (Fin v → Fin M)).card := Finset.card_le_univ E
          _ = M ^ v := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      simpa using hcard_univ
    · have hne : e.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀⟩ := hne
      have hE0 : E = ∅ := by
        ext t
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact Nat.not_lt_zero _ (hall u₀ hu₀)
      rw [hE0, Finset.card_empty]
      exact Nat.zero_le _
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    let g : (Fin v → Fin M) → (↥e → Fin a) × ({z : Fin v // z ∉ e} → Fin M) :=
      fun t => (fun u => if h : (t u.1).val < a then ⟨(t u.1).val, h⟩ else ⟨0, ha_pos⟩,
        fun z => t z.1)
    have hinj : Set.InjOn g (E : Set (Fin v → Fin M)) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have ht₁' := (Finset.mem_filter.mp ht₁).2
      have ht₂' := (Finset.mem_filter.mp ht₂).2
      funext u
      by_cases hue : u ∈ e
      · have h1 := congr_fun (congr_arg Prod.fst hEq) ⟨u, hue⟩
        have hlt1 : (t₁ u).val < a := ht₁' u hue
        have hlt2 : (t₂ u).val < a := ht₂' u hue
        simp only [g, hlt1, hlt2, ↓reduceDIte] at h1
        exact Fin.ext (congr_arg (Fin.val : Fin a → ℕ) h1)
      · exact congr_fun (congr_arg Prod.snd hEq) ⟨u, hue⟩
    have hle := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    have hcard_cod : (Finset.univ : Finset ((↥e → Fin a) × ({z : Fin v // z ∉ e} → Fin M))).card =
        a ^ n * M ^ (v - n) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, he]
      congr 2
      have hcard_compl : Fintype.card {z : Fin v // z ∉ e} = (Finset.univ \ e).card := by
        let Ψ : {z : Fin v // z ∉ e} ≃ ↥(Finset.univ \ e) :=
          { toFun := fun z => ⟨z.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, z.2⟩⟩
            invFun := fun z => ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.card_congr Ψ, Fintype.card_coe]
      rw [hcard_compl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, he]
    simpa [hcard_cod] using hle

/-- Counting vertices of an `n`-subset falling into `[b, M)`: at most `(M - b) ^ n * M ^ (v - n)`
assignments `t : Fin v → Fin M`. -/
private theorem card_all_ge_le {v M b n : ℕ} (e : Finset (Fin v)) (he : e.card = n) :
    (Finset.univ.filter fun t : Fin v → Fin M => ∀ u ∈ e, b ≤ (t u).val).card ≤
      (M - b) ^ n * M ^ (v - n) := by
  classical
  set E : Finset (Fin v → Fin M) :=
    Finset.univ.filter fun t : Fin v → Fin M => ∀ u ∈ e, b ≤ (t u).val
  by_cases hMb : M ≤ b
  · have hsub0 : M - b = 0 := Nat.sub_eq_zero_of_le hMb
    by_cases hn : n = 0
    · subst hn
      have hcard_univ : E.card ≤ M ^ v := by
        calc E.card ≤ (Finset.univ : Finset (Fin v → Fin M)).card := Finset.card_le_univ E
          _ = M ^ v := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      simpa using hcard_univ
    · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hE0 : E = ∅ := by
        ext t
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        have := (t u₀).isLt
        have := hall u₀ hu₀
        omega
      rw [hE0, Finset.card_empty]
      exact Nat.zero_le _
  · have hMb_pos : 0 < M - b := by omega
    let g : (Fin v → Fin M) → (↥e → Fin (M - b)) × ({z : Fin v // z ∉ e} → Fin M) :=
      fun t => (fun u => if h : b ≤ (t u.1).val then ⟨(t u.1).val - b, by
        have := (t u.1).isLt; omega⟩ else ⟨0, hMb_pos⟩, fun z => t z.1)
    have hinj : Set.InjOn g (E : Set (Fin v → Fin M)) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have ht₁' := (Finset.mem_filter.mp ht₁).2
      have ht₂' := (Finset.mem_filter.mp ht₂).2
      funext u
      by_cases hue : u ∈ e
      · have h1 := congr_fun (congr_arg Prod.fst hEq) ⟨u, hue⟩
        have hge1 : b ≤ (t₁ u).val := ht₁' u hue
        have hge2 : b ≤ (t₂ u).val := ht₂' u hue
        simp only [g, hge1, hge2, ↓reduceDIte] at h1
        have hval := congr_arg (Fin.val : Fin (M - b) → ℕ) h1
        dsimp only at hval
        exact Fin.ext (by omega)
      · exact congr_fun (congr_arg Prod.snd hEq) ⟨u, hue⟩
    have hle := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    have hcard_cod :
        (Finset.univ : Finset ((↥e → Fin (M - b)) × ({z : Fin v // z ∉ e} → Fin M))).card =
          (M - b) ^ n * M ^ (v - n) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, he]
      congr 2
      have hcard_compl : Fintype.card {z : Fin v // z ∉ e} = (Finset.univ \ e).card := by
        let Ψ : {z : Fin v // z ∉ e} ≃ ↥(Finset.univ \ e) :=
          { toFun := fun z => ⟨z.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, z.2⟩⟩
            invFun := fun z => ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.card_congr Ψ, Fintype.card_coe]
      rw [hcard_compl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, he]
    simpa [hcard_cod] using hle

/-- Counting assignments where a dangerous pair `(e, f)` (`e ∩ f = {x}`) has `t(x) ∈ [a, b)`
and `t(u) ≤ t(x) ≤ t(w)` for all `u ∈ e`, `w ∈ f`. -/
private theorem card_pair_mid_le {v M a b n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {e f : Finset (Fin v)} {x : Fin v}
    (he : e.card = n) (hf : f.card = n) (hinter : e ∩ f = {x}) :
    ((Finset.univ.filter fun t : Fin v → Fin M =>
      a ≤ (t x).val ∧ (t x).val < b ∧
      (∀ u ∈ e, (t u).val ≤ (t x).val) ∧ (∀ w ∈ f, (t x).val ≤ (t w).val)).card : ℝ) ≤
      ((b - a : ℕ) : ℝ) * (((M + 1 : ℝ) / 2) ^ 2) ^ (n - 1) * (M : ℝ) ^ (v - (2 * n - 1)) := by
  classical
  have hxe : x ∈ e := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self x)).1
  have hxf : x ∈ f := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self x)).2
  set e' : Finset (Fin v) := e.erase x
  set f' : Finset (Fin v) := f.erase x
  set U : Finset (Fin v) := e ∪ f
  have he'_card : e'.card = n - 1 := by rw [Finset.card_erase_of_mem hxe, he]
  have hf'_card : f'.card = n - 1 := by rw [Finset.card_erase_of_mem hxf, hf]
  have hU_card : U.card = 2 * n - 1 := by
    have h1 := Finset.card_union_add_card_inter e f
    change U.card + (e ∩ f).card = e.card + f.card at h1
    rw [he, hf, hinter, Finset.card_singleton] at h1
    omega
  have hdisj_ef' : Disjoint e' f' := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hmem : u ∈ e ∩ f :=
      Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hu1, Finset.mem_of_mem_erase hu2⟩
    rw [hinter, Finset.mem_singleton] at hmem
    exact Finset.ne_of_mem_erase hu1 hmem
  let E : Finset (Fin v → Fin M) :=
    Finset.univ.filter fun t : Fin v → Fin M =>
      a ≤ (t x).val ∧ (t x).val < b ∧
      (∀ u ∈ e, (t u).val ≤ (t x).val) ∧ (∀ w ∈ f, (t x).val ≤ (t w).val)
  let Es (s : ℕ) : Finset (Fin v → Fin M) :=
    E.filter fun t => (t x).val = s
  have hE_sub : E ⊆ (Finset.Ico a b).biUnion Es := by
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    exact Finset.mem_biUnion.mpr
      ⟨(t x).val, Finset.mem_Ico.mpr ⟨ht'.1, ht'.2.1⟩, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  have hEs_card : ∀ s ∈ Finset.Ico a b,
      ((Es s).card : ℝ) ≤ (((M + 1 : ℝ) / 2) ^ 2) ^ (n - 1) * (M : ℝ) ^ (v - (2 * n - 1)) := by
    intro s _
    by_cases hsM : s < M
    · have hs1_pos : 0 < s + 1 := Nat.succ_pos s
      have hMs_pos : 0 < M - s := by omega
      let g : (Fin v → Fin M) →
          (↥e' → Fin (s + 1)) × (↥f' → Fin (M - s)) × ({z : Fin v // z ∉ U} → Fin M) :=
        fun t =>
          (fun u => if h : (t u.1).val < s + 1 then ⟨(t u.1).val, h⟩ else ⟨0, hs1_pos⟩,
           fun w => if h : s ≤ (t w.1).val then ⟨(t w.1).val - s, by
             have := (t w.1).isLt; omega⟩ else ⟨0, hMs_pos⟩,
           fun z => t z.1)
      have hinj : Set.InjOn g (Es s : Set (Fin v → Fin M)) := by
        intro t₁ ht₁ t₂ ht₂ hEq
        obtain ⟨ht₁E, ht₁s⟩ := Finset.mem_filter.mp ht₁
        obtain ⟨ht₂E, ht₂s⟩ := Finset.mem_filter.mp ht₂
        have ht₁' := (Finset.mem_filter.mp ht₁E).2
        have ht₂' := (Finset.mem_filter.mp ht₂E).2
        funext u
        by_cases hux : u = x
        · subst hux; exact Fin.ext (ht₁s.trans ht₂s.symm)
        · by_cases hue : u ∈ e
          · have hue' : u ∈ e' := Finset.mem_erase.mpr ⟨hux, hue⟩
            have h1 := congr_fun (congr_arg Prod.fst hEq) ⟨u, hue'⟩
            have hle1 : (t₁ u).val < s + 1 := by have := ht₁'.2.2.1 u hue; omega
            have hle2 : (t₂ u).val < s + 1 := by have := ht₂'.2.2.1 u hue; omega
            simp only [g, hle1, hle2, ↓reduceDIte] at h1
            exact Fin.ext (congr_arg (Fin.val : Fin (s + 1) → ℕ) h1)
          · by_cases huf : u ∈ f
            · have huf' : u ∈ f' := Finset.mem_erase.mpr ⟨hux, huf⟩
              have h2 := congr_fun (congr_arg (fun p => p.2.1) hEq) ⟨u, huf'⟩
              have hge1 : s ≤ (t₁ u).val := by have := ht₁'.2.2.2 u huf; omega
              have hge2 : s ≤ (t₂ u).val := by have := ht₂'.2.2.2 u huf; omega
              simp only [g, hge1, hge2, ↓reduceDIte] at h2
              have hval := congr_arg (Fin.val : Fin (M - s) → ℕ) h2
              dsimp only at hval
              exact Fin.ext (by omega)
            · have huU : u ∉ U := by
                simp only [U, Finset.mem_union, not_or]
                exact ⟨hue, huf⟩
              exact congr_fun (congr_arg (fun p => p.2.2) hEq) ⟨u, huU⟩
      have hle_nat := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
      have hcard_compl : Fintype.card {z : Fin v // z ∉ U} = v - (2 * n - 1) := by
        let Ψ : {z : Fin v // z ∉ U} ≃ ↥(Finset.univ \ U) :=
          { toFun := fun z => ⟨z.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, z.2⟩⟩
            invFun := fun z => ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.card_congr Ψ, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, hU_card]
      have hcard_cod :
          (Finset.univ : Finset ((↥e' → Fin (s + 1)) × (↥f' → Fin (M - s)) ×
            ({z : Fin v // z ∉ U} → Fin M))).card =
            (s + 1) ^ (n - 1) * (M - s) ^ (n - 1) * M ^ (v - (2 * n - 1)) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_coe, Fintype.card_coe, he'_card, hf'_card, hcard_compl, mul_assoc]
      rw [hcard_cod] at hle_nat
      have hleR : ((Es s).card : ℝ) ≤
          (((s + 1 : ℕ) : ℝ) * ((M - s : ℕ) : ℝ)) ^ (n - 1) * (M : ℝ) ^ (v - (2 * n - 1)) := by
        rw [mul_pow]
        exact_mod_cast hle_nat
      have hamgm : ((s + 1 : ℕ) : ℝ) * ((M - s : ℕ) : ℝ) ≤ ((M + 1 : ℝ) / 2) ^ 2 := by
        have hsum : ((s + 1 : ℕ) : ℝ) + ((M - s : ℕ) : ℝ) = (M : ℝ) + 1 := by
          have : (s + 1) + (M - s) = M + 1 := by omega
          exact_mod_cast this
        nlinarith [sq_nonneg (((s + 1 : ℕ) : ℝ) - ((M - s : ℕ) : ℝ))]
      have hpow : (((s + 1 : ℕ) : ℝ) * ((M - s : ℕ) : ℝ)) ^ (n - 1) ≤
          (((M + 1 : ℝ) / 2) ^ 2) ^ (n - 1) :=
        pow_le_pow_left₀ (by positivity) hamgm (n - 1)
      exact le_trans hleR (mul_le_mul_of_nonneg_right hpow (by positivity))
    · have hEs0 : Es s = ∅ := by
        ext t
        simp only [Es, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, hts⟩
        have := (t x).isLt
        omega
      rw [hEs0, Finset.card_empty, Nat.cast_zero]
      positivity
  calc (E.card : ℝ)
      ≤ (((Finset.Ico a b).biUnion Es).card : ℝ) := by exact_mod_cast Finset.card_le_card hE_sub
    _ ≤ (∑ s ∈ Finset.Ico a b, (Es s).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ s ∈ Finset.Ico a b, ((Es s).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _s ∈ Finset.Ico a b,
          (((M + 1 : ℝ) / 2) ^ 2) ^ (n - 1) * (M : ℝ) ^ (v - (2 * n - 1)) :=
          Finset.sum_le_sum hEs_card
    _ = ((b - a : ℕ) : ℝ) * (((M + 1 : ℝ) / 2) ^ 2) ^ (n - 1) * (M : ℝ) ^ (v - (2 * n - 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc]

/-- `Fin v` specialization of `hasPropertyB_of_ck_two` for `v ≥ 2 * n - 1`. -/
private theorem hasPropertyB_of_ck_two_fin {v n : ℕ} (hn : 2 ≤ n) (hv_ge : 2 * n - 1 ≤ v)
    {k p : ℝ} (hk : 0 < k) (hp0 : 0 < p) (hp1 : p < 1)
    (hcond : k * (1 - p) ^ n + k ^ 2 * p < 1)
    {F' : Finset (Finset (Fin v))} (hunif' : ∀ e ∈ F', e.card = n)
    (hcard' : (F'.card : ℝ) ≤ k * (2 : ℝ) ^ (n - 1)) :
    F'.HasPropertyB := by
  classical
  set m : ℕ := F'.card
  set gap : ℝ := 1 - (k * (1 - p) ^ n + k ^ 2 * p)
  have hgap_pos : 0 < gap := sub_pos.mpr hcond
  set δ : ℝ := gap / k ^ 2
  have hδ_pos : 0 < δ := by positivity
  set η : ℝ := min (1 / 2) (δ / (4 * (p + δ / 4)))
  have hη_pos : 0 < η := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (max 2 (8 / δ)) ((2 * (n : ℝ)) / η))
  set M : ℕ := max 2 M₀
  have hM_ge2 : 2 ≤ M := le_max_left 2 M₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_gt_8δ : 8 / δ < (M : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right 2 _) (le_max_left _ _)) hM₀)
      (by exact_mod_cast le_max_right 2 M₀)
  have hM_gt_2nη : 2 * (n : ℝ) / η < (M : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM₀)
      (by exact_mod_cast le_max_right 2 M₀)
  have h2M_le : 2 / (M : ℝ) ≤ δ / 4 := by
    have h2 : 8 < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM_gt_8δ
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h2nM_le : (2 * ((n - 1 : ℕ) : ℝ)) / (M : ℝ) ≤ η := by
    have h1 : 2 * (n : ℝ) < (M : ℝ) * η := (div_lt_iff₀ hη_pos).mp hM_gt_2nη
    have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    rw [div_le_iff₀ hM_pos]
    nlinarith
  have h2nM_le_half : (2 * ((n - 1 : ℕ) : ℝ)) / (M : ℝ) ≤ 1 / 2 :=
    le_trans h2nM_le (min_le_left _ _)
  have hexp_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Real.exp t ≤ 1 + 2 * t := by
    intro t ht0 ht1
    have h1 : 1 - t ≤ (Real.exp t)⁻¹ := by
      rw [← Real.exp_neg]
      have := Real.add_one_le_exp (-t)
      linarith
    have hpos1 : 0 < 1 - t := by linarith
    have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
      have h2 := inv_anti₀ hpos1 h1
      rwa [inv_inv] at h2
    have h3 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_iff_one_le_mul₀ hpos1]
      nlinarith [mul_nonneg ht0 (show 0 ≤ 1 - 2 * t by linarith)]
    exact le_trans hinv h3
  set a : ℕ := Nat.floor ((M : ℝ) * (1 - p) / 2)
  set b : ℕ := M - a
  have ha_le_real : (a : ℝ) ≤ (M : ℝ) * (1 - p) / 2 := Nat.floor_le (by positivity)
  have ha_gt_real : (M : ℝ) * (1 - p) / 2 - 1 < (a : ℝ) := Nat.sub_one_lt_floor _
  have h2a_le_M : 2 * a ≤ M := by
    have h2a : (2 * a : ℝ) ≤ (M : ℝ) := by nlinarith
    exact_mod_cast h2a
  have hba_le : ((b - a : ℕ) : ℝ) / (M : ℝ) ≤ p + 2 / (M : ℝ) := by
    have hba_eq : ((b - a : ℕ) : ℝ) = (M : ℝ) - 2 * (a : ℝ) := by
      have hnat : b - a + 2 * a = M := by omega
      have hR : ((b - a : ℕ) : ℝ) + 2 * (a : ℝ) = (M : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hba_eq, div_le_iff₀ hM_pos]
    have hcancel : (p + 2 / (M : ℝ)) * (M : ℝ) = p * (M : ℝ) + 2 := by field_simp
    rw [hcancel]
    linarith
  have hpow_M1 : (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) ≤
      Real.exp ((2 * ((n - 1 : ℕ) : ℝ)) / (M : ℝ)) := by
    have h1 : (M + 1 : ℝ) / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) := by
      have hEq : (M + 1 : ℝ) / (M : ℝ) = 1 / (M : ℝ) + 1 := by field_simp; ring
      rw [hEq]
      exact Real.add_one_le_exp (1 / (M : ℝ))
    calc ((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))
        ≤ (Real.exp (1 / (M : ℝ))) ^ (2 * (n - 1)) :=
            pow_le_pow_left₀ (by positivity) h1 (2 * (n - 1))
      _ = Real.exp (((2 * (n - 1) : ℕ) : ℝ) * (1 / (M : ℝ))) :=
            (Real.exp_natCast_mul (2 * (n - 1)) (1 / (M : ℝ))).symm
      _ = Real.exp ((2 * ((n - 1 : ℕ) : ℝ)) / (M : ℝ)) := by
            congr 1; push_cast; ring
  have hpair_factor :
      (((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) < p + δ := by
    have h1 : ((b - a : ℕ) : ℝ) / (M : ℝ) ≤ p + δ / 4 := le_trans hba_le (by linarith)
    have h2 : (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) ≤
        1 + 2 * ((2 * ((n - 1 : ℕ) : ℝ)) / (M : ℝ)) :=
      le_trans hpow_M1 (hexp_le _ (by positivity) h2nM_le_half)
    have h3 : 2 * ((2 * ((n - 1 : ℕ) : ℝ)) / (M : ℝ)) ≤ δ / (2 * (p + δ / 4)) := by
      have hη' := le_trans h2nM_le (min_le_right _ _)
      have hEq : 2 * (δ / (4 * (p + δ / 4))) = δ / (2 * (p + δ / 4)) := by
        have hpos : 0 < p + δ / 4 := by positivity
        field_simp
        ring
      linarith
    have h4 : (p + δ / 4) * (1 + δ / (2 * (p + δ / 4))) = p + 3 * δ / 4 := by
      have hpos : 0 < p + δ / 4 := by positivity
      field_simp
      ring
    have h5 : (((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) ≤
        (p + δ / 4) * (1 + δ / (2 * (p + δ / 4))) :=
      mul_le_mul h1 (le_trans h2 (by linarith)) (by positivity) (by positivity)
    linarith
  let evB (e : Finset (Fin v)) : Finset (Fin v → Fin M) :=
    Finset.univ.filter fun t : Fin v → Fin M => ∀ u ∈ e, (t u).val < a
  let evR (e : Finset (Fin v)) : Finset (Fin v → Fin M) :=
    Finset.univ.filter fun t : Fin v → Fin M => ∀ u ∈ e, b ≤ (t u).val
  let pairs : Finset (Finset (Fin v) × Finset (Fin v)) :=
    (F' ×ˢ F').filter fun ef => (ef.1 ∩ ef.2).card = 1
  let evP (ef : Finset (Fin v) × Finset (Fin v)) : Finset (Fin v → Fin M) :=
    Finset.univ.filter fun t : Fin v → Fin M =>
      ∃ x : Fin v, ef.1 ∩ ef.2 = {x} ∧ a ≤ (t x).val ∧ (t x).val < b ∧
        (∀ u ∈ ef.1, (t u).val ≤ (t x).val) ∧ (∀ w ∈ ef.2, (t x).val ≤ (t w).val)
  let badAll : Finset (Fin v → Fin M) :=
    F'.biUnion evB ∪ F'.biUnion evR ∪ pairs.biUnion evP
  have hB_card : ∀ e ∈ F', ((evB e).card : ℝ) ≤ ((1 - p) / 2) ^ n * (M : ℝ) ^ v := by
    intro e he
    have h1 : ((evB e).card : ℝ) ≤ (a : ℝ) ^ n * (M : ℝ) ^ (v - n) := by
      exact_mod_cast card_all_lt_le (M := M) (a := a) e (hunif' e he)
    have ha_pow : (a : ℝ) ^ n ≤ ((M : ℝ) * (1 - p) / 2) ^ n :=
      pow_le_pow_left₀ (by positivity) ha_le_real n
    have hvn : n + (v - n) = v := by omega
    calc ((evB e).card : ℝ)
        ≤ ((M : ℝ) * (1 - p) / 2) ^ n * (M : ℝ) ^ (v - n) :=
            le_trans h1 (mul_le_mul_of_nonneg_right ha_pow (by positivity))
      _ = ((1 - p) / 2) ^ n * ((M : ℝ) ^ n * (M : ℝ) ^ (v - n)) := by
            rw [show (M : ℝ) * (1 - p) / 2 = (1 - p) / 2 * (M : ℝ) by ring, mul_pow]; ring
      _ = ((1 - p) / 2) ^ n * (M : ℝ) ^ v := by rw [← pow_add, hvn]
  have hR_card : ∀ e ∈ F', ((evR e).card : ℝ) ≤ ((1 - p) / 2) ^ n * (M : ℝ) ^ v := by
    intro e he
    have hMb : M - b = a := by omega
    have h1 : ((evR e).card : ℝ) ≤ (a : ℝ) ^ n * (M : ℝ) ^ (v - n) := by
      have h := card_all_ge_le (M := M) (b := b) e (hunif' e he)
      rw [hMb] at h
      exact_mod_cast h
    have ha_pow : (a : ℝ) ^ n ≤ ((M : ℝ) * (1 - p) / 2) ^ n :=
      pow_le_pow_left₀ (by positivity) ha_le_real n
    have hvn : n + (v - n) = v := by omega
    calc ((evR e).card : ℝ)
        ≤ ((M : ℝ) * (1 - p) / 2) ^ n * (M : ℝ) ^ (v - n) :=
            le_trans h1 (mul_le_mul_of_nonneg_right ha_pow (by positivity))
      _ = ((1 - p) / 2) ^ n * ((M : ℝ) ^ n * (M : ℝ) ^ (v - n)) := by
            rw [show (M : ℝ) * (1 - p) / 2 = (1 - p) / 2 * (M : ℝ) by ring, mul_pow]; ring
      _ = ((1 - p) / 2) ^ n * (M : ℝ) ^ v := by rw [← pow_add, hvn]
  have hP_card : ∀ ef ∈ pairs, ((evP ef).card : ℝ) ≤
      ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
        ((2 : ℝ) ^ (n - 1)) ^ 2) * (M : ℝ) ^ v := by
    intro ef hef
    obtain ⟨hef_prod, hcard1⟩ := Finset.mem_filter.mp hef
    obtain ⟨heF, hfF⟩ := Finset.mem_product.mp hef_prod
    obtain ⟨x, hinter⟩ := Finset.card_eq_one.mp hcard1
    have hEq : evP ef = Finset.univ.filter fun t : Fin v → Fin M =>
        a ≤ (t x).val ∧ (t x).val < b ∧
        (∀ u ∈ ef.1, (t u).val ≤ (t x).val) ∧ (∀ w ∈ ef.2, (t x).val ≤ (t w).val) := by
      ext t
      simp only [evP, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x', hx', hrest⟩
        have hxx' : x' = x := Finset.singleton_injective (hx'.symm.trans hinter)
        subst hxx'; exact hrest
      · intro hrest; exact ⟨x, hinter, hrest⟩
    rw [hEq]
    have hraw := card_pair_mid_le (M := M) (a := a) (b := b) (by omega) (by omega)
      (hunif' ef.1 heF) (hunif' ef.2 hfF) hinter
    have hv_split : (2 * n - 1) + (v - (2 * n - 1)) = v := by omega
    have hpow_2n1 : (M : ℝ) ^ (2 * n - 1) = (M : ℝ) * (M : ℝ) ^ (2 * (n - 1)) := by
      have : 2 * n - 1 = 1 + 2 * (n - 1) := by omega
      rw [this, pow_add, pow_one]
    have hrew : ((b - a : ℕ) : ℝ) * (((M + 1 : ℝ) / 2) ^ 2) ^ (n - 1) *
          (M : ℝ) ^ (v - (2 * n - 1)) =
        ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
          ((2 : ℝ) ^ (n - 1)) ^ 2) * (M : ℝ) ^ v := by
      conv_rhs => rw [← hv_split, pow_add, hpow_2n1]
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      have hsq : (((M + 1 : ℝ) / 2) ^ 2) ^ (n - 1) =
          ((M + 1 : ℝ) ^ (2 * (n - 1))) / ((2 : ℝ) ^ (n - 1)) ^ 2 := by
        rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 (n - 1), pow_mul]
        ring
      rw [hsq, div_pow]
      field_simp [hMne]
    linarith
  have hbad_lt : (badAll.card : ℝ) < (M : ℝ) ^ v := by
    have hunion1 : (badAll.card : ℝ) ≤
        ((F'.biUnion evB).card : ℝ) + ((F'.biUnion evR).card : ℝ) +
        ((pairs.biUnion evP).card : ℝ) := by
      have h1 : badAll.card ≤ (F'.biUnion evB ∪ F'.biUnion evR).card + (pairs.biUnion evP).card :=
        Finset.card_union_le _ _
      have h2 : (F'.biUnion evB ∪ F'.biUnion evR).card ≤
          (F'.biUnion evB).card + (F'.biUnion evR).card := Finset.card_union_le _ _
      exact_mod_cast (by omega : badAll.card ≤
        (F'.biUnion evB).card + (F'.biUnion evR).card + (pairs.biUnion evP).card)
    have hsumB : ((F'.biUnion evB).card : ℝ) ≤ (m : ℝ) * (((1 - p) / 2) ^ n * (M : ℝ) ^ v) := by
      calc ((F'.biUnion evB).card : ℝ)
          ≤ ∑ e ∈ F', ((evB e).card : ℝ) := by
              have := Finset.card_biUnion_le (s := F') (t := evB)
              exact_mod_cast this
        _ ≤ ∑ _e ∈ F', (((1 - p) / 2) ^ n * (M : ℝ) ^ v) := Finset.sum_le_sum hB_card
        _ = (m : ℝ) * (((1 - p) / 2) ^ n * (M : ℝ) ^ v) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hsumR : ((F'.biUnion evR).card : ℝ) ≤ (m : ℝ) * (((1 - p) / 2) ^ n * (M : ℝ) ^ v) := by
      calc ((F'.biUnion evR).card : ℝ)
          ≤ ∑ e ∈ F', ((evR e).card : ℝ) := by
              have := Finset.card_biUnion_le (s := F') (t := evR)
              exact_mod_cast this
        _ ≤ ∑ _e ∈ F', (((1 - p) / 2) ^ n * (M : ℝ) ^ v) := Finset.sum_le_sum hR_card
        _ = (m : ℝ) * (((1 - p) / 2) ^ n * (M : ℝ) ^ v) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hpairs_card : (pairs.card : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hsub : pairs.card ≤ (F' ×ˢ F').card := Finset.card_filter_le _ _
      rw [Finset.card_product] at hsub
      have hR : (pairs.card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast hsub
      linarith [sq (m : ℝ)]
    have hsumP : ((pairs.biUnion evP).card : ℝ) ≤
        (m : ℝ) ^ 2 *
          ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
            ((2 : ℝ) ^ (n - 1)) ^ 2) * (M : ℝ) ^ v := by
      calc ((pairs.biUnion evP).card : ℝ)
          ≤ ∑ ef ∈ pairs, ((evP ef).card : ℝ) := by
              have := Finset.card_biUnion_le (s := pairs) (t := evP)
              exact_mod_cast this
        _ ≤ ∑ _ef ∈ pairs,
              ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
                ((2 : ℝ) ^ (n - 1)) ^ 2) * (M : ℝ) ^ v := Finset.sum_le_sum hP_card
        _ = (pairs.card : ℝ) *
              ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
                ((2 : ℝ) ^ (n - 1)) ^ 2) * (M : ℝ) ^ v := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (m : ℝ) ^ 2 *
              ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
                ((2 : ℝ) ^ (n - 1)) ^ 2) * (M : ℝ) ^ v := by
              gcongr
    have hBR_le : 2 * (m : ℝ) * ((1 - p) / 2) ^ n ≤ k * (1 - p) ^ n := by
      have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        have : n = 1 + (n - 1) := by omega
        conv_lhs => rw [this, pow_add, pow_one]
      calc 2 * (m : ℝ) * ((1 - p) / 2) ^ n
          ≤ 2 * (k * (2 : ℝ) ^ (n - 1)) * ((1 - p) / 2) ^ n := by gcongr
        _ = k * (1 - p) ^ n := by
              rw [div_pow, h2n]
              field_simp
    have hP_lt : (m : ℝ) ^ 2 *
        ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
          ((2 : ℝ) ^ (n - 1)) ^ 2) < k ^ 2 * (p + δ) := by
      have hm2 : (m : ℝ) ^ 2 ≤ (k * (2 : ℝ) ^ (n - 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcard' 2
      have hpos2 : (0 : ℝ) < ((2 : ℝ) ^ (n - 1)) ^ 2 := by positivity
      calc (m : ℝ) ^ 2 *
            ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
              ((2 : ℝ) ^ (n - 1)) ^ 2)
          ≤ (k * (2 : ℝ) ^ (n - 1)) ^ 2 *
            ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
              ((2 : ℝ) ^ (n - 1)) ^ 2) := by gcongr
        _ = k ^ 2 * ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1)))) := by
              rw [mul_pow]; field_simp [ne_of_gt hpos2]
        _ < k ^ 2 * (p + δ) := mul_lt_mul_of_pos_left hpair_factor (by positivity)
    have hsum_lt_one : k * (1 - p) ^ n + k ^ 2 * (p + δ) = 1 := by
      simp only [δ, gap]
      field_simp [ne_of_gt hk]
      ring
    have hMv_pos : (0 : ℝ) < (M : ℝ) ^ v := by positivity
    have hcoeff_lt : 2 * (m : ℝ) * ((1 - p) / 2) ^ n +
        (m : ℝ) ^ 2 *
          ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
            ((2 : ℝ) ^ (n - 1)) ^ 2) < 1 := by linarith
    have hbad_bound : (badAll.card : ℝ) ≤
        (2 * (m : ℝ) * ((1 - p) / 2) ^ n +
          (m : ℝ) ^ 2 *
            ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
              ((2 : ℝ) ^ (n - 1)) ^ 2)) * (M : ℝ) ^ v := by
      linarith
    calc (badAll.card : ℝ)
        ≤ (2 * (m : ℝ) * ((1 - p) / 2) ^ n +
            (m : ℝ) ^ 2 *
              ((((b - a : ℕ) : ℝ) / (M : ℝ)) * (((M + 1 : ℝ) / (M : ℝ)) ^ (2 * (n - 1))) /
                ((2 : ℝ) ^ (n - 1)) ^ 2)) * (M : ℝ) ^ v := hbad_bound
      _ < 1 * (M : ℝ) ^ v := mul_lt_mul_of_pos_right hcoeff_lt hMv_pos
      _ = (M : ℝ) ^ v := one_mul _
  have hbad_lt_univ : badAll.card < (Finset.univ : Finset (Fin v → Fin M)).card := by
    have hcard_univ : ((Finset.univ : Finset (Fin v → Fin M)).card : ℝ) = (M : ℝ) ^ v := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      norm_cast
    exact_mod_cast (hcard_univ ▸ hbad_lt)
  obtain ⟨t, -, ht_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt_univ
  refine ⟨greedyColorR F' (r := 2) (by decide) t, ?_⟩
  by_contra hnot_proper
  obtain ⟨e, heF, f, hfF, x, hinter, hmax, hmin⟩ :=
    exists_conflicting_pair_of_not_proper (fun e he => by rw [hunif' e he]; omega) t hnot_proper
  refine ht_not_bad ?_
  by_cases hxa : (t x).val < a
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.mpr ⟨e, heF, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun u hu => lt_of_le_of_lt (hmax u hu) hxa⟩⟩
  · by_cases hxb : b ≤ (t x).val
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨f, hfF, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun w hw => le_trans hxb (hmin w hw)⟩⟩
    · refine Finset.mem_union_right _ ?_
      have hpair_mem : (e, f) ∈ pairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨heF, hfF⟩, by rw [hinter, Finset.card_singleton]⟩
      exact Finset.mem_biUnion.mpr ⟨(e, f), hpair_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨x, hinter, by omega, by omega, hmax, hmin⟩⟩⟩

/-- **Cherkashin–Kozik (2015) finite criterion for Property B (`r = 2`):**
for every `n ≥ 2`, `p ∈ (0, 1)`, and `k > 0`, if
$$k (1 - p)^n + k^2 p < 1,$$
then every `n`-uniform hypergraph `F` with `|F| ≤ k · 2 ^ (n - 1)` has Property B. -/
theorem hasPropertyB_of_ck_two {α : Type*} [DecidableEq α]
    {n : ℕ} (hn : 2 ≤ n) {k p : ℝ} (hk : 0 < k) (hp0 : 0 < p) (hp1 : p < 1)
    (hcond : k * (1 - p) ^ n + k ^ 2 * p < 1)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hcard : (F.card : ℝ) ≤ k * (2 : ℝ) ^ (n - 1)) :
    F.HasPropertyB := by
  classical
  let V : Finset α := F.biUnion id
  let eV : ↥V ≃ Fin V.card := Fintype.equivFinOfCardEq (Fintype.card_coe V)
  by_cases hFempty : F = ∅
  · subst hFempty
    exact ⟨fun _ => 0, by simp⟩
  have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
  obtain ⟨e₀, he₀⟩ := hFne
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hunif e₀ he₀]; omega : 0 < e₀.card)
  have hx₀V : x₀ ∈ V := Finset.mem_biUnion.mpr ⟨e₀, he₀, hx₀⟩
  let toFin : α → Fin V.card := fun x =>
    if hx : x ∈ V then eV ⟨x, hx⟩ else eV ⟨x₀, hx₀V⟩
  let F' : Finset (Finset (Fin V.card)) := F.image (Finset.image toFin)
  have hunif' : ∀ e' ∈ F', e'.card = n := by
    intro e' he'
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp he'
    have hinj : Set.InjOn toFin (e : Set α) := by
      intro x hx y hy hxy
      have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e, heF, hx⟩
      have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨e, heF, hy⟩
      simp only [toFin, hxV, hyV, ↓reduceDIte] at hxy
      exact congr_arg Subtype.val (eV.injective hxy)
    rw [Finset.card_image_of_injOn hinj]
    exact hunif e heF
  have hcard' : (F'.card : ℝ) ≤ k * (2 : ℝ) ^ (n - 1) := by
    have hle : F'.card ≤ F.card := Finset.card_image_le
    exact le_trans (by exact_mod_cast hle) hcard
  suffices hB' : F'.HasPropertyB by
    obtain ⟨c, hc⟩ := hB'
    refine ⟨c ∘ toFin, fun e he => ?_⟩
    obtain ⟨u, hu, w, hw, huw⟩ := hc (e.image toFin) (Finset.mem_image_of_mem _ he)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨x, hx, y, hy, huw⟩
  rcases le_or_gt (2 * n - 1) V.card with hv_ge | hv_lt
  · exact hasPropertyB_of_ck_two_fin hn hv_ge hk hp0 hp1 hcond hunif' hcard'
  · refine hasPropertyB_of_support_card_le (by omega) hunif' ?_
    calc (F'.biUnion id).card
        ≤ (Finset.univ : Finset (Fin V.card)).card := Finset.card_le_univ _
      _ = V.card := by simp
      _ ≤ 2 * n - 2 := by omega

/-- Elementary upper bound `Real.log x ≤ 2 * Real.sqrt x` for all `x > 0`. -/
theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq_pos
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt (le_of_lt hx)]
    rw [Real.log_pow]
    norm_num
  linarith

/-- **Two-colour lower bound (asymptotic order: Radhakrishnan–Srinivasan 2000; improved constant:
Cherkashin–Kozik 2015):** proved here in the range `c < Real.sqrt 2`, for all sufficiently large
`n`,
$$c \sqrt{\frac{n}{\ln n}} 2^{n - 1} < m(n).$$ -/
theorem radhakrishnan_srinivasan_sharp {c : ℝ} (hc : c < Real.sqrt 2) :
    ∀ᶠ n : ℕ in atTop,
      c * Real.sqrt ((n : ℝ) / Real.log n) * (2 : ℝ) ^ (n - 1) < (propertyBNumber n : ℝ) := by
  -- If `c ≤ 0`, the bound is trivial since `propertyBNumber n ≥ 1`.
  by_cases hc0 : c ≤ 0
  · refine eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < (propertyBNumber n : ℝ) := by
      have := two_pow_pred_le_propertyBNumber (by omega : 1 ≤ n)
      have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      exact_mod_cast (by omega : 0 < propertyBNumber n)
    have hnonpos : c * Real.sqrt ((n : ℝ) / Real.log n) * (2 : ℝ) ^ (n - 1) ≤ 0 := by
      have : 0 ≤ Real.sqrt ((n : ℝ) / Real.log n) * (2 : ℝ) ^ (n - 1) := by positivity
      nlinarith
    linarith
  · push Not at hc0
    have hc2_lt : c ^ 2 / 2 < 1 := by
      have hsq : c ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      linarith
    set ε : ℝ := (1 - c ^ 2 / 2) / 3
    have hε_pos : 0 < ε := by simp only [ε]; linarith
    -- Require `log n ≥ L₀` large enough that:
    -- 1. `c^2 / log n < ε`
    -- 2. `c^2 / √(log n) < ε`
    -- 3. `c^2 * |log c| / log n < ε`
    -- 4. `log n ≥ max 4 (c^2 + 1)` and `n ≥ max 37 (⌈exp L₀⌉ + 1)`
    set L₀ : ℝ := max (max (max 4 (c ^ 2 + 1)) (|Real.log c| + 1))
      (max ((c ^ 2 / ε) + 1) (max ((c ^ 2 / ε) ^ 2 + 1) ((c ^ 2 * |Real.log c| / ε) + 1)))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp L₀)
    refine eventually_atTop.mpr ⟨max 37 N₀, fun n hn => ?_⟩
    have hn37 : 37 ≤ n := le_trans (le_max_left 37 N₀) hn
    have hnN₀ : N₀ ≤ n := le_trans (le_max_right 37 N₀) hn
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hexp_lt_n : Real.exp L₀ < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN₀)
    have hlog_gt_L₀ : L₀ < Real.log (n : ℝ) := by
      rw [← Real.log_exp L₀]
      exact Real.log_lt_log (Real.exp_pos L₀) hexp_lt_n
    have hlog_ge4 : (4 : ℝ) < Real.log (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
        hlog_gt_L₀
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlog_gt_c2 : c ^ 2 + 1 < Real.log (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
        hlog_gt_L₀
    have hlog_gt_logc : |Real.log c| + 1 < Real.log (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_gt_L₀
    have hlog_gt_c2ε : c ^ 2 / ε < Real.log (n : ℝ) := by
      have hL : c ^ 2 / ε + 1 ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hlog_gt_sq : (c ^ 2 / ε) ^ 2 < Real.log (n : ℝ) := by
      have hL : (c ^ 2 / ε) ^ 2 + 1 ≤ L₀ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      linarith
    have hlog_gt_abs : c ^ 2 * |Real.log c| / ε < Real.log (n : ℝ) := by
      have hL : c ^ 2 * |Real.log c| / ε + 1 ≤ L₀ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
      linarith
    -- Define `k` and `p` following Cherkashin–Kozik (2015).
    set k : ℝ := c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
    have hk_pos : 0 < k := by positivity
    have hk_lt_n : k < (n : ℝ) := by
      have hsq : k ^ 2 < (n : ℝ) ^ 2 := by
        have hk2 : k ^ 2 = c ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) := by
          simp only [k, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / Real.log (n : ℝ))]
        rw [hk2]
        have h1 : c ^ 2 / Real.log (n : ℝ) < 1 := (div_lt_one hlog_pos).mpr (by linarith)
        have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        calc c ^ 2 * ((n : ℝ) / Real.log (n : ℝ))
            = (c ^ 2 / Real.log (n : ℝ)) * (n : ℝ) := by ring
          _ < 1 * (n : ℝ) := mul_lt_mul_of_pos_right h1 hnR_pos
          _ < (n : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right hn_gt1 hnR_pos
          _ = (n : ℝ) ^ 2 := by ring
      nlinarith
    have hnk_gt1 : 1 < (n : ℝ) / k := (one_lt_div hk_pos).mpr hk_lt_n
    set p : ℝ := Real.log ((n : ℝ) / k) / (n : ℝ)
    have hp0 : 0 < p := div_pos (Real.log_pos hnk_gt1) hnR_pos
    -- Show `p < 1`: `log(n / k) < log(n * log n) / ...` actually even simpler: `log(n / k) ≤ n / k - 1`?
    -- Better: `log(n / k) = log n - log k`; we have `k ≥ c * √(n / log n) ≥ c`? Even simpler:
    -- `n / k = √(n * log n) / c`, and `log(n / k) = (1/2) log n + (1/2) log(log n) - log c`.
    have hlog_nk_eq : Real.log ((n : ℝ) / k) =
        Real.log (n : ℝ) / 2 + Real.log (Real.log (n : ℝ)) / 2 - Real.log c := by
      have hnk_eq : (n : ℝ) / k = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / c := by
        simp only [k]
        rw [Real.sqrt_div (le_of_lt hnR_pos), Real.sqrt_mul (le_of_lt hnR_pos)]
        have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnR_pos)
        have hsl_ne : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog_pos)
        have hc_ne : c ≠ 0 := ne_of_gt hc0
        field_simp [hsn_ne, hsl_ne, hc_ne]
        nlinarith [Real.mul_self_sqrt (le_of_lt hnR_pos)]
      rw [hnk_eq, Real.log_div (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hnR_pos hlog_pos)))
          (ne_of_gt hc0),
        Real.log_sqrt (le_of_lt (mul_pos hnR_pos hlog_pos)),
        Real.log_mul (ne_of_gt hnR_pos) (ne_of_gt hlog_pos)]
      ring
    -- Verify `p < 1` cleanly using `log n ≤ 2 * √n` and `n ≥ 37`.
    have hp1 : p < 1 := by
      have hlog_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) :=
        log_le_two_mul_sqrt hlog_pos
      have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
          rw [Real.le_sqrt (by norm_num) (le_of_lt hlog_pos)]; linarith
        nlinarith [Real.sq_sqrt (le_of_lt hlog_pos)]
      have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := log_le_two_mul_sqrt hnR_pos
      have hsqn_ge6 : (6 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hnR_pos)]
        have : (36 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 36 ≤ n)
        linarith
      have hneg_logc : -Real.log c ≤ |Real.log c| := neg_le_abs _
      rw [show p = Real.log ((n : ℝ) / k) / (n : ℝ) from rfl, div_lt_one hnR_pos, hlog_nk_eq]
      nlinarith [Real.sq_sqrt (le_of_lt hnR_pos)]
    -- Term 1: `k * (1 - p) ^ n < ε`.
    have hterm1 : k * (1 - p) ^ n < ε := by
      have h1 : 1 - p ≤ Real.exp (-p) := by
        have := Real.add_one_le_exp (-p); linarith
      have h1p_nonneg : 0 ≤ 1 - p := by linarith
      have hpow : (1 - p) ^ n ≤ Real.exp (-(n : ℝ) * p) := by
        calc (1 - p) ^ n
            ≤ (Real.exp (-p)) ^ n := pow_le_pow_left₀ h1p_nonneg h1 n
          _ = Real.exp ((n : ℝ) * (-p)) := (Real.exp_natCast_mul n (-p)).symm
          _ = Real.exp (-(n : ℝ) * p) := by ring_nf
      have hnp : -(n : ℝ) * p = -Real.log ((n : ℝ) / k) := by
        simp only [p]
        field_simp [ne_of_gt hnR_pos]
      have hexp_eq : Real.exp (-(n : ℝ) * p) = k / (n : ℝ) := by
        rw [hnp, Real.exp_neg, Real.exp_log (by positivity : 0 < (n : ℝ) / k), inv_div]
      have hk2_eq : k * (k / (n : ℝ)) = c ^ 2 / Real.log (n : ℝ) := by
        have hk2 : k ^ 2 = c ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) := by
          simp only [k, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / Real.log (n : ℝ))]
        calc k * (k / (n : ℝ)) = k ^ 2 / (n : ℝ) := by ring
          _ = c ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) / (n : ℝ) := by rw [hk2]
          _ = c ^ 2 / Real.log (n : ℝ) := by field_simp [ne_of_gt hnR_pos]
      have hc2_lt_ε : c ^ 2 / Real.log (n : ℝ) < ε := by
        rw [div_lt_iff₀ hlog_pos]
        have := (div_lt_iff₀ hε_pos).mp hlog_gt_c2ε
        linarith
      calc k * (1 - p) ^ n
          ≤ k * Real.exp (-(n : ℝ) * p) := mul_le_mul_of_nonneg_left hpow (le_of_lt hk_pos)
        _ = k * (k / (n : ℝ)) := by rw [hexp_eq]
        _ = c ^ 2 / Real.log (n : ℝ) := hk2_eq
        _ < ε := hc2_lt_ε
    -- Term 2: `k ^ 2 * p < c ^ 2 / 2 + 2 * ε`.
    have hterm2 : k ^ 2 * p < c ^ 2 / 2 + 2 * ε := by
      have hk2p : k ^ 2 * p = c ^ 2 * (Real.log ((n : ℝ) / k) / Real.log (n : ℝ)) := by
        have hk2 : k ^ 2 = c ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) := by
          simp only [k, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / Real.log (n : ℝ))]
        simp only [p]
        rw [hk2]
        field_simp [ne_of_gt hnR_pos, ne_of_gt hlog_pos]
      rw [hk2p, hlog_nk_eq]
      have hloglog_le : Real.log (Real.log (n : ℝ)) / 2 ≤ Real.sqrt (Real.log (n : ℝ)) := by
        have := log_le_two_mul_sqrt hlog_pos
        linarith
      have htermA : c ^ 2 * (Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ)) < ε := by
        have hsqrt_gt : c ^ 2 / ε < Real.sqrt (Real.log (n : ℝ)) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ c ^ 2 / ε)]
          exact Real.sqrt_lt_sqrt (by positivity) hlog_gt_sq
        have hEq : Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) =
            (Real.sqrt (Real.log (n : ℝ)))⁻¹ := by
          have hspos := Real.sqrt_pos.mpr hlog_pos
          rw [div_eq_iff (ne_of_gt hlog_pos)]
          have hmul := Real.mul_self_sqrt (le_of_lt hlog_pos)
          field_simp [ne_of_gt hspos]
          linarith
        rw [hEq, ← div_eq_mul_inv, div_lt_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
        have := (div_lt_iff₀ hε_pos).mp hsqrt_gt
        linarith
      have htermB : c ^ 2 * (-Real.log c / Real.log (n : ℝ)) < ε := by
        have h1 : c ^ 2 * |Real.log c| / Real.log (n : ℝ) < ε := by
          rw [div_lt_iff₀ hlog_pos]
          have := (div_lt_iff₀ hε_pos).mp hlog_gt_abs
          linarith
        have h2 : -Real.log c ≤ |Real.log c| := neg_le_abs _
        have h3 : c ^ 2 * (-Real.log c / Real.log (n : ℝ)) ≤
            c ^ 2 * |Real.log c| / Real.log (n : ℝ) := by
          have : -Real.log c / Real.log (n : ℝ) ≤ |Real.log c| / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right h2 (le_of_lt hlog_pos)
          have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ c ^ 2)
          simpa [mul_div_assoc] using hmul
        linarith
      have hsplit : c ^ 2 * ((Real.log (n : ℝ) / 2 + Real.log (Real.log (n : ℝ)) / 2 -
            Real.log c) / Real.log (n : ℝ)) =
          c ^ 2 / 2 + c ^ 2 * ((Real.log (Real.log (n : ℝ)) / 2) / Real.log (n : ℝ)) +
          c ^ 2 * (-Real.log c / Real.log (n : ℝ)) := by
        field_simp [ne_of_gt hlog_pos]
        ring
      rw [hsplit]
      have hmono : c ^ 2 * ((Real.log (Real.log (n : ℝ)) / 2) / Real.log (n : ℝ)) ≤
          c ^ 2 * (Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
        gcongr
      linarith
    -- Apply `hasPropertyB_of_ck_two` to a minimal `n`-uniform counterexample!
    by_contra hle
    push Not at hle
    have hmem : propertyBNumber n ∈ counterexampleSizes n :=
      Nat.sInf_mem (counterexampleSizes_nonempty (by omega))
    obtain ⟨v, A, hcA, hB⟩ := hmem
    let F : Finset (Finset (Fin v)) := Finset.univ.image A
    have hunif : ∀ e ∈ F, e.card = n := by
      intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
      exact hcA i
    have hFcard : (F.card : ℝ) ≤ k * (2 : ℝ) ^ (n - 1) := by
      have hle_m : F.card ≤ propertyBNumber n := by
        simpa [F] using (Finset.card_image_le
          (s := (Finset.univ : Finset (Fin (propertyBNumber n)))) (f := A))
      exact le_trans (by exact_mod_cast hle_m) hle
    have hck_lt1 : k * (1 - p) ^ n + k ^ 2 * p < 1 := by
      simp only [ε] at hterm1 hterm2
      linarith
    exact hB (hasPropertyB_of_ck_two (by omega) hk_pos hp0 hp1 hck_lt1 hunif hFcard)

/-- **Radhakrishnan–Srinivasan (2000) asymptotic lower bound:**
$$m(n) = \Omega\!\left(2^n \sqrt{\frac{n}{\ln n}}\right).$$ -/
theorem radhakrishnan_srinivasan_isBigO :
    (fun n : ℕ => (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) / Real.log n)) =O[atTop]
      (fun n : ℕ => (propertyBNumber n : ℝ)) := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hev := radhakrishnan_srinivasan_sharp h1
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hev, eventually_ge_atTop 2] with n hlt hn
  have hnonneg_lhs : 0 ≤ (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) / Real.log n) := by positivity
  have hnonneg_rhs : 0 ≤ (propertyBNumber n : ℝ) := by positivity
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs]
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have : n = 1 + (n - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  rw [h2n]
  linarith

end PropertyBNumber
