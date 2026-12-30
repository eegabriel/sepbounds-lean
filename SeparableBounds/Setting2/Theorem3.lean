import SeparableBounds.Setting2.Transport
import SeparableBounds.Setting2.Gabriel

/-!
# Theorem 3 and Result 5 for every index

> **Theorem 3** (`thm:II_T5b`). Assuming any randomization, `eq:Rjoint2` or `eq:Rsw2`
> or `totR2`, known ordering `A, L, M, Y`, and consistency, the sharp bounds for
> `NDE(a, a', a'')` are identical to the bounds given in Gabriel et al. (2023).

The supplement prints these bounds for `a = a' = a''` (`gabLB2`, `gabUB2`).  This file
transcribes the other six pairs from the supplement of Gabriel et al. (2023), at
<https://sachsmc.github.io/twomediatorbounds/bounds-lookup.html>, and proves that all
eight are sharp: `thm3_isLeast` and `thm3_isGreatest`, for every `(a, a', a'')`, under each
of the three randomization assumptions.  With the alignment of
`SeparableBounds.Setting2.Separable` this gives Result 5 for every `(a_m, a_l)`
(`res5_all_isLeast`, `res5_all_isGreatest`).

**Notation.**  Gabriel et al. write `p_{y m₁ m₂·x}` with the first mediator, here `L`,
before the second.  This is `p x m₁ m₂ y`.  Section `app:bounds` of the present paper
writes `p_{yml·a}`, with `M` before `L`.

**The proof.**  Each formula is a maximum or minimum of linear forms.  The lists
`br…` record their coefficients, and `Cert` is evaluated on them by Lean's kernel
(`decide +kernel`), which adds no axioms.  `transport_isLeast` of
`SeparableBounds.Setting2.Transport` then gives validity and attainment.  Upper bounds
are lower bounds for the negative of the effect.
-/

namespace SeparableBounds
namespace Setting2

open Finset

variable {p : Bool → Bool → Bool → Bool → ℝ}

/-- The direct effect as a difference of two nested counterfactuals. -/
lemma nde2_eq_total (a a' a'' : Bool) (q : RT2 → ℝ) :
    nde2 a a' a'' q = total ⟨𝟙, a, a', a''⟩ ⟨𝟘, a, a', a''⟩ q := by
  refine sum_congr rfl fun r _ => ?_
  simp only [ndeCoeff2, cost, b2i, Nested.val, Nested.med]
  push_cast
  rfl

/-! ## Maxima and minima of lists -/

/-- The largest element of a list. -/
def maxOf : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: l => max x (maxOf (y :: l))

/-- The smallest element of a list. -/
def minOf : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: l => min x (minOf (y :: l))

lemma maxOf_eq : ∀ (l : List ℝ) (x : ℝ), x ∈ l → (∀ y ∈ l, y ≤ x) → maxOf l = x
  | [], _, h, _ => by simp at h
  | [z], x, h, _ => by simp at h; rw [h]; rfl
  | z :: y :: l, x, h, hm => by
    rw [maxOf]
    have hz := hm z (by simp)
    have hle : ∀ w ∈ y :: l, w ≤ x := fun w hw => hm w (List.mem_cons_of_mem _ hw)
    have hub : ∀ (l : List ℝ), l ≠ [] → (∀ w ∈ l, w ≤ x) → maxOf l ≤ x := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a l ih =>
        intro _ h
        cases l with
        | nil => exact h a (by simp)
        | cons b l =>
          exact max_le (h a (by simp)) (ih (by simp) fun w hw => h w (List.mem_cons_of_mem _ hw))
    rcases List.mem_cons.1 h with h' | h'
    · rw [h', max_eq_left]; rw [← h']; exact hub _ (by simp) hle
    · rw [maxOf_eq (y :: l) x h' hle, max_eq_right hz]

lemma minOf_neg : ∀ l : List ℝ, minOf l = -maxOf (l.map fun x => -x)
  | [] => by simp [minOf, maxOf]
  | [x] => by simp [minOf, maxOf]
  | x :: y :: l => by
    have ih := minOf_neg (y :: l)
    simp only [List.map_cons] at ih ⊢
    rw [minOf, ih, maxOf, ← min_neg_neg, neg_neg]

/-! ## Reading a branch -/

lemma eval_mk (hp : IsObs2 p) (c u0 u1 u2 u3 u4 u5 u6 u7 v0 v1 v2 v3 v4 v5 v6 v7 : ℤ) :
    Branch.eval ⟨c, [u0, u1, u2, u3, u4, u5, u6, u7], [v0, v1, v2, v3, v4, v5, v6, v7]⟩ p
      = c + (u0 * p 𝟘 𝟘 𝟘 𝟘 + u1 * p 𝟘 𝟘 𝟘 𝟙 + u2 * p 𝟘 𝟘 𝟙 𝟘 + u3 * p 𝟘 𝟘 𝟙 𝟙
          + u4 * p 𝟘 𝟙 𝟘 𝟘 + u5 * p 𝟘 𝟙 𝟘 𝟙 + u6 * p 𝟘 𝟙 𝟙 𝟘 + u7 * p 𝟘 𝟙 𝟙 𝟙)
        + (v0 * p 𝟙 𝟘 𝟘 𝟘 + v1 * p 𝟙 𝟘 𝟘 𝟙 + v2 * p 𝟙 𝟘 𝟙 𝟘 + v3 * p 𝟙 𝟘 𝟙 𝟙
          + v4 * p 𝟙 𝟙 𝟘 𝟘 + v5 * p 𝟙 𝟙 𝟘 𝟙 + v6 * p 𝟙 𝟙 𝟙 𝟘 + v7 * p 𝟙 𝟙 𝟙 𝟙) := by
  have h := total_expand2 hp 𝟘
  simp [Branch.eval, Branch.U, Branch.V, pos, cellMass, Fintype.sum_prod_type]
  linear_combination (c : ℝ) * h

lemma le_maxOf {l : List ℝ} {x : ℝ} (hx : x ∈ l) : x ≤ maxOf l := by
  have hex : ∀ l : List ℝ, l ≠ [] → ∃ m ∈ l, ∀ y ∈ l, y ≤ m := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a l ih =>
      intro _
      by_cases h : l = []
      · subst h; exact ⟨a, by simp, by simp⟩
      · obtain ⟨m, hm, hle⟩ := ih h
        rcases le_total a m with h' | h'
        · exact ⟨m, List.mem_cons_of_mem _ hm, fun y hy => by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact h'
            · exact hle y hy⟩
        · exact ⟨a, by simp, fun y hy => by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact le_refl _
            · exact (hle y hy).trans h'⟩
  obtain ⟨m, hm, hle⟩ := hex l (List.ne_nil_of_mem hx)
  rw [maxOf_eq l m hm hle]; exact hle x hx

/-- The bridge used for each formula: a printed list whose entries are the values of
certified branches is a sharp lower bound. -/
lemma least_of_cert (hp : IsObs2 p) {s t : Nested} {Bs : List Branch} (hne : Bs ≠ [])
    (hc : Cert (H s t) Bs = true) {l : List ℝ} (hl : l = Bs.map fun b => b.eval p) :
    IsLeast {z | ∃ q ∈ Fjoint2 p, total s t q = z} (maxOf l) := by
  obtain ⟨b, hb, hmax, h⟩ := transport_isLeast hp hne hc
  rw [hl, maxOf_eq _ (b.eval p) (List.mem_map.2 ⟨b, hb, rfl⟩) fun y hy => by
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hy; exact hmax b' hb']
  exact h

/-- A sharp lower bound on `t - s` is, with signs reversed, a sharp upper bound on
`s - t`. -/
lemma greatest_of_least {s t : Nested} {l : List ℝ}
    (h : IsLeast {z | ∃ q ∈ Fjoint2 p, total t s q = z} (maxOf (l.map fun x => -x))) :
    IsGreatest {z | ∃ q ∈ Fjoint2 p, total s t q = z} (minOf l) := by
  obtain ⟨⟨q, hq, hv⟩, hlb⟩ := h
  rw [total_swap] at hv
  rw [minOf_neg]
  refine ⟨⟨q, hq, by rw [← hv, neg_neg]⟩, ?_⟩
  rintro z ⟨q', hq', rfl⟩
  have := hlb ⟨q', hq', rfl⟩
  rw [total_swap] at this
  linarith

lemma greatest_of_cert (hp : IsObs2 p) {s t : Nested} {Bs : List Branch} (hne : Bs ≠ [])
    (hc : Cert (H t s) Bs = true) {l : List ℝ}
    (hl : (l.map fun x => -x) = Bs.map fun b => b.eval p) :
    IsGreatest {z | ∃ q ∈ Fjoint2 p, total s t q = z} (minOf l) :=
  greatest_of_least (least_of_cert hp hne hc hl)

/-- Match a printed list with the values of its branches, entry by entry. -/
syntax "match_branches" ident : tactic
macro_rules
  | `(tactic| match_branches $hp) => `(tactic|
      (simp only [List.map_cons, List.map_nil, eval_mk $hp]
       repeat' (first | rfl | refine congrArg₂ List.cons ?_ ?_)
       all_goals (push_cast; ring)))

/-! ## `NDE(1, 0, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NDE(1, 0, 0)`, their `NDE-100`. -/
def gab100LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟙 - 2 * p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -1 - p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + 2 * p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -3 + 2 * p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + 2 * p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -1 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -1]

/-- Coefficients of `gab100LB`. -/
def br100LB : List Branch := [
  ⟨0, [-1, -1, 0, 0, 0, -1, 1, 0], [-2, -2, -2, -1, -1, -1, -1, 0]⟩,
  ⟨-1, [0, -1, 1, 0, -1, -1, 0, 0], [0, 0, 0, 1, -1, -1, -1, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 2, 1, 1, 0], [-1, 0, -1, -1, 0, 1, 0, 0]⟩,
  ⟨-3, [2, 1, 1, 0, 1, 1, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0]⟩,
  ⟨0, [-1, -1, 0, 0, -1, -1, 0, 0], [-1, -1, -1, 0, -1, -1, -1, 0]⟩,
  ⟨0, [-1, -1, 0, 0, 0, -1, 0, 0], [-1, -1, -1, -1, -1, -1, -1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 1, 0], [-1, -1, -1, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, -1, 0, 0, -1, -1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, -1, 0]⟩,
  ⟨-1, [0, 0, 1, 0, 1, 0, 0, 0], [-1, 0, -1, -1, -1, -1, -1, 0]⟩,
  ⟨-2, [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 1, 1, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 0, 0], [-1, 0, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert100LB : Cert (H ⟨𝟙, 𝟙, 𝟘, 𝟘⟩ ⟨𝟘, 𝟙, 𝟘, 𝟘⟩) br100LB = true := by
  decide +kernel

theorem nde100_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nde2 𝟙 𝟘 𝟘 q = t} (gab100LB p) := by
  simp only [nde2_eq_total]
  exact least_of_cert hp (by simp [br100LB]) cert100LB (by rw [br100LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NDE(1, 0, 0)`, their `NDE-100`. -/
def gab100UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘,
    2 + p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - 2 * p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    2 * p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + 2 * p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘
      + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    1,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟙 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    1 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟘 - 2 * p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - 2 * p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙
      - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘]

/-- Coefficients of `gab100UB`, with signs reversed. -/
def br100UB : List Branch := [
  ⟨-1, [0, 0, -1, -1, 0, 1, -1, 0], [0, -1, -1, -1, 1, 0, 0, 0]⟩,
  ⟨-2, [-1, 0, 0, 1, -1, -1, 0, 0], [1, 1, 2, 1, 0, 0, 1, 0]⟩,
  ⟨0, [-2, -2, -1, -1, -2, -1, -1, 0], [-1, -1, 0, -1, 0, 0, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, 0, 0, -1, -1, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0]⟩,
  ⟨-1, [-1, -1, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, -1, 0], [-1, -1, 0, -1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, 0, -1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, 0, 0, 0, -1, -1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, 0, -1, -1, -1, -1, -1, 0], [0, 0, 1, 0, 1, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 1, 0]⟩,
  ⟨-2, [0, 1, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 1, 0, 0], [0, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 1, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨-1, [0, 0, -1, -1, 0, 0, -1, 0], [0, 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 1, 1, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨-3, [1, 2, 0, 1, 1, 1, 0, 0], [2, 1, 1, 1, 1, 0, 0, 0]⟩]

lemma cert100UB : Cert (H ⟨𝟘, 𝟙, 𝟘, 𝟘⟩ ⟨𝟙, 𝟙, 𝟘, 𝟘⟩) br100UB = true := by
  decide +kernel

theorem nde100_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nde2 𝟙 𝟘 𝟘 q = t} (gab100UB p) := by
  simp only [nde2_eq_total]
  exact greatest_of_cert hp (by simp [br100UB]) cert100UB (by rw [br100UB]; match_branches hp)

/-! ## `NDE(0, 1, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NDE(0, 1, 0)`, their `NDE-010`. -/
def gab010LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟙
      - 2 * p 𝟙 𝟘 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟙 𝟙 - 2 * p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -3 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + 2 * p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + 2 * p 𝟙 𝟘 𝟙 𝟙,
    -1 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙
      - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -3 + 2 * p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + 2 * p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -1]

/-- Coefficients of `gab010LB`. -/
def br010LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 1, 0], [-2, -2, -2, -2, -2, -1, -1, 0]⟩,
  ⟨-3, [1, 1, 2, 1, 0, 0, 0, 0], [0, 1, 1, 2, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 1, 0, 0, 0], [-1, -1, -1, -1, 0, 1, -1, 0]⟩,
  ⟨-3, [2, 1, 1, 1, 0, 0, 0, 0], [1, 2, 0, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 0, -1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 1, 0], [-1, -1, -1, -1, -1, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 0, 0], [-1, -1, -1, -1, 0, 0, -1, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert010LB : Cert (H ⟨𝟙, 𝟘, 𝟙, 𝟘⟩ ⟨𝟘, 𝟘, 𝟙, 𝟘⟩) br010LB = true := by
  decide +kernel

theorem nde010_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nde2 𝟘 𝟙 𝟘 q = t} (gab010LB p) := by
  simp only [nde2_eq_total]
  exact least_of_cert hp (by simp [br010LB]) cert010LB (by rw [br010LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NDE(0, 1, 0)`, their `NDE-010`. -/
def gab010UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - 2 * p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - 2 * p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - 2 * p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 * p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟘 𝟙 + 2 * p 𝟘 𝟘 𝟙 𝟘 + 2 * p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙
      + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    1,
    2 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟘 - 2 * p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - 2 * p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘]

/-- Coefficients of `gab010UB`, with signs reversed. -/
def br010UB : List Branch := [
  ⟨-2, [-1, -1, -1, -1, 0, 1, 0, 0], [0, 0, 0, 0, 2, 1, 1, 0]⟩,
  ⟨-3, [1, 1, 1, 2, 0, 0, 0, 0], [1, 0, 2, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-2, -2, -2, -2, -1, -1, -1, 0], [-1, -1, -1, -1, 0, -1, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, -1, 0], [-1, -1, -1, -1, 0, -1, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]⟩,
  ⟨-2, [0, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-3, [1, 2, 1, 1, 0, 0, 0, 0], [2, 1, 1, 0, 0, 0, 0, 0]⟩]

lemma cert010UB : Cert (H ⟨𝟘, 𝟘, 𝟙, 𝟘⟩ ⟨𝟙, 𝟘, 𝟙, 𝟘⟩) br010UB = true := by
  decide +kernel

theorem nde010_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nde2 𝟘 𝟙 𝟘 q = t} (gab010UB p) := by
  simp only [nde2_eq_total]
  exact greatest_of_cert hp (by simp [br010UB]) cert010UB (by rw [br010UB]; match_branches hp)

/-! ## `NDE(0, 0, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NDE(0, 0, 1)`, their `NDE-001`. -/
def gab001LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟘
      - 2 * p 𝟙 𝟘 𝟘 𝟙 - 2 * p 𝟙 𝟘 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -3 + p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + 2 * p 𝟙 𝟘 𝟙 𝟙,
    -2 + 2 * p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      + p 𝟙 𝟙 𝟘 𝟙,
    -3 + 2 * p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + 2 * p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟙,
    -1]

/-- Coefficients of `gab001LB`. -/
def br001LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, -1, 1, 0], [-2, -2, -2, -2, -1, -1, -1, 0]⟩,
  ⟨-3, [1, 0, 2, 1, 0, 0, 0, 0], [1, 1, 1, 2, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 2, 1, 1, 0], [-1, -1, -1, -1, 0, 1, 0, 0]⟩,
  ⟨-3, [2, 1, 1, 0, 0, 0, 0, 0], [1, 2, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, -1, 0, 0], [-1, -1, -1, -1, -1, -1, -1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert001LB : Cert (H ⟨𝟙, 𝟘, 𝟘, 𝟙⟩ ⟨𝟘, 𝟘, 𝟘, 𝟙⟩) br001LB = true := by
  decide +kernel

theorem nde001_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nde2 𝟘 𝟘 𝟙 q = t} (gab001LB p) := by
  simp only [nde2_eq_total]
  exact least_of_cert hp (by simp [br001LB]) cert001LB (by rw [br001LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NDE(0, 0, 1)`, their `NDE-001`. -/
def gab001UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - 2 * p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - 2 * p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 * p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟘 𝟙 + 2 * p 𝟘 𝟘 𝟙 𝟘 + 2 * p 𝟘 𝟘 𝟙 𝟙 + 2 * p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙
      + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    1,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟘 - 2 * p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - 2 * p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `gab001UB`, with signs reversed. -/
def br001UB : List Branch := [
  ⟨-1, [-1, -1, -1, -1, 0, 1, -1, 0], [-1, -1, -1, -1, 1, 0, 0, 0]⟩,
  ⟨-3, [0, 1, 1, 2, 0, 0, 0, 0], [1, 1, 2, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-2, -2, -2, -2, -2, -1, -1, 0], [-1, -1, -1, -1, 0, 0, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, 0, -1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, -1, 0], [0, 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-3, [1, 2, 0, 1, 0, 0, 0, 0], [2, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert001UB : Cert (H ⟨𝟘, 𝟘, 𝟘, 𝟙⟩ ⟨𝟙, 𝟘, 𝟘, 𝟙⟩) br001UB = true := by
  decide +kernel

theorem nde001_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nde2 𝟘 𝟘 𝟙 q = t} (gab001UB p) := by
  simp only [nde2_eq_total]
  exact greatest_of_cert hp (by simp [br001UB]) cert001UB (by rw [br001UB]; match_branches hp)

/-! ## `NDE(1, 1, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NDE(1, 1, 0)`, their `NDE-110`. -/
def gab110LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟙
      - 2 * p 𝟙 𝟘 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟙 𝟙 - 2 * p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -3 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + 2 * p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + 2 * p 𝟙 𝟘 𝟙 𝟙,
    -1 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙
      - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -3 + 2 * p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + 2 * p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -1]

/-- Coefficients of `gab110LB`. -/
def br110LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 1, 0], [-2, -2, -2, -2, -2, -1, -1, 0]⟩,
  ⟨-3, [1, 1, 2, 1, 0, 0, 0, 0], [0, 1, 1, 2, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 1, 0, 0, 0], [-1, -1, -1, -1, 0, 1, -1, 0]⟩,
  ⟨-3, [2, 1, 1, 1, 0, 0, 0, 0], [1, 2, 0, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 0, -1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 1, 0], [-1, -1, -1, -1, -1, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 0, 0], [-1, -1, -1, -1, 0, 0, -1, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert110LB : Cert (H ⟨𝟙, 𝟙, 𝟙, 𝟘⟩ ⟨𝟘, 𝟙, 𝟙, 𝟘⟩) br110LB = true := by
  decide +kernel

theorem nde110_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nde2 𝟙 𝟙 𝟘 q = t} (gab110LB p) := by
  simp only [nde2_eq_total]
  exact least_of_cert hp (by simp [br110LB]) cert110LB (by rw [br110LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NDE(1, 1, 0)`, their `NDE-110`. -/
def gab110UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - 2 * p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - 2 * p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - 2 * p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 * p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟘 𝟙 + 2 * p 𝟘 𝟘 𝟙 𝟘 + 2 * p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙
      + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    1,
    2 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟘 - 2 * p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - 2 * p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘]

/-- Coefficients of `gab110UB`, with signs reversed. -/
def br110UB : List Branch := [
  ⟨-2, [-1, -1, -1, -1, 0, 1, 0, 0], [0, 0, 0, 0, 2, 1, 1, 0]⟩,
  ⟨-3, [1, 1, 1, 2, 0, 0, 0, 0], [1, 0, 2, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-2, -2, -2, -2, -1, -1, -1, 0], [-1, -1, -1, -1, 0, -1, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, -1, 0], [-1, -1, -1, -1, 0, -1, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]⟩,
  ⟨-2, [0, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-3, [1, 2, 1, 1, 0, 0, 0, 0], [2, 1, 1, 0, 0, 0, 0, 0]⟩]

lemma cert110UB : Cert (H ⟨𝟘, 𝟙, 𝟙, 𝟘⟩ ⟨𝟙, 𝟙, 𝟙, 𝟘⟩) br110UB = true := by
  decide +kernel

theorem nde110_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nde2 𝟙 𝟙 𝟘 q = t} (gab110UB p) := by
  simp only [nde2_eq_total]
  exact greatest_of_cert hp (by simp [br110UB]) cert110UB (by rw [br110UB]; match_branches hp)

/-! ## `NDE(1, 0, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NDE(1, 0, 1)`, their `NDE-101`. -/
def gab101LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟘
      - 2 * p 𝟙 𝟘 𝟘 𝟙 - 2 * p 𝟙 𝟘 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -3 + p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + 2 * p 𝟙 𝟘 𝟙 𝟙,
    -2 + 2 * p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      + p 𝟙 𝟙 𝟘 𝟙,
    -3 + 2 * p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + 2 * p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟙,
    -1]

/-- Coefficients of `gab101LB`. -/
def br101LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, -1, 1, 0], [-2, -2, -2, -2, -1, -1, -1, 0]⟩,
  ⟨-3, [1, 0, 2, 1, 0, 0, 0, 0], [1, 1, 1, 2, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 2, 1, 1, 0], [-1, -1, -1, -1, 0, 1, 0, 0]⟩,
  ⟨-3, [2, 1, 1, 0, 0, 0, 0, 0], [1, 2, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, -1, 0, 0], [-1, -1, -1, -1, -1, -1, -1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert101LB : Cert (H ⟨𝟙, 𝟙, 𝟘, 𝟙⟩ ⟨𝟘, 𝟙, 𝟘, 𝟙⟩) br101LB = true := by
  decide +kernel

theorem nde101_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nde2 𝟙 𝟘 𝟙 q = t} (gab101LB p) := by
  simp only [nde2_eq_total]
  exact least_of_cert hp (by simp [br101LB]) cert101LB (by rw [br101LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NDE(1, 0, 1)`, their `NDE-101`. -/
def gab101UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - 2 * p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - 2 * p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 * p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟘 𝟙 + 2 * p 𝟘 𝟘 𝟙 𝟘 + 2 * p 𝟘 𝟘 𝟙 𝟙 + 2 * p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙
      + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    1,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟘 - 2 * p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - 2 * p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `gab101UB`, with signs reversed. -/
def br101UB : List Branch := [
  ⟨-1, [-1, -1, -1, -1, 0, 1, -1, 0], [-1, -1, -1, -1, 1, 0, 0, 0]⟩,
  ⟨-3, [0, 1, 1, 2, 0, 0, 0, 0], [1, 1, 2, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-2, -2, -2, -2, -2, -1, -1, 0], [-1, -1, -1, -1, 0, 0, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, 0, -1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, -1, 0], [0, 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-3, [1, 2, 0, 1, 0, 0, 0, 0], [2, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert101UB : Cert (H ⟨𝟘, 𝟙, 𝟘, 𝟙⟩ ⟨𝟙, 𝟙, 𝟘, 𝟙⟩) br101UB = true := by
  decide +kernel

theorem nde101_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nde2 𝟙 𝟘 𝟙 q = t} (gab101UB p) := by
  simp only [nde2_eq_total]
  exact greatest_of_cert hp (by simp [br101UB]) cert101UB (by rw [br101UB]; match_branches hp)

/-! ## `NDE(0, 1, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NDE(0, 1, 1)`, their `NDE-011`. -/
def gab011LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟘 - 2 * p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - 2 * p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + 2 * p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    -3 + 2 * p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + 2 * p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    -1 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -1]

/-- Coefficients of `gab011LB`. -/
def br011LB : List Branch := [
  ⟨0, [-1, -1, 0, -1, 0, 0, 1, 0], [-2, -2, -1, -1, -2, -1, -1, 0]⟩,
  ⟨-2, [1, 1, 2, 1, 0, 0, 1, 0], [-1, 0, 0, 1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, -1, -1, -1, 1, 0, 0, 0], [0, 0, -1, -1, 0, 1, -1, 0]⟩,
  ⟨-3, [2, 1, 1, 1, 1, 0, 0, 0], [1, 2, 0, 1, 1, 1, 0, 0]⟩,
  ⟨0, [-1, -1, 0, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, -1, -1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 0, -1, 0]⟩,
  ⟨-1, [0, 0, 1, 0, 0, 0, 1, 0], [-1, -1, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 1, 0], [-1, -1, 0, 0, -1, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 1, 0, 1, 0, 0, 0], [-1, 0, -1, -1, -1, -1, -1, 0]⟩,
  ⟨-1, [0, -1, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, -1, -1, 0, 0, -1, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, 1, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert011LB : Cert (H ⟨𝟙, 𝟘, 𝟙, 𝟙⟩ ⟨𝟘, 𝟘, 𝟙, 𝟙⟩) br011LB = true := by
  decide +kernel

theorem nde011_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nde2 𝟘 𝟙 𝟙 q = t} (gab011LB p) := by
  simp only [nde2_eq_total]
  exact least_of_cert hp (by simp [br011LB]) cert011LB (by rw [br011LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NDE(0, 1, 1)`, their `NDE-011`. -/
def gab011UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - 2 * p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    1 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    2 * p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟘 𝟙 + 2 * p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘
      + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    1,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟙 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    1 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘,
    3 - p 𝟘 𝟘 𝟘 𝟘 - 2 * p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - 2 * p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙
      - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙]

/-- Coefficients of `gab011UB`, with signs reversed. -/
def br011UB : List Branch := [
  ⟨-2, [-1, 0, -1, -1, 0, 1, 0, 0], [1, 1, 0, 0, 2, 1, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 1, -1, -1, -1, 0], [0, -1, 1, 0, -1, -1, 0, 0]⟩,
  ⟨0, [-2, -2, -2, -1, -1, -1, -1, 0], [-1, -1, 0, 0, 0, -1, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, 0, -1, -1, -1, 0], [-1, -1, 0, 0, -1, -1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, -1, 0], [-1, -1, 0, 0, 0, -1, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]⟩,
  ⟨-1, [-1, 0, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨-1, [-1, 0, -1, -1, -1, -1, -1, 0], [0, 0, 1, 0, 1, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 1, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 1, 0, 0, 0, 0], [0, -1, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 1, 1, 1, 0]⟩,
  ⟨-2, [0, 1, 0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 1, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, -1, -1, -1, 0], [0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-3, [1, 2, 1, 1, 0, 1, 0, 0], [2, 1, 1, 0, 1, 1, 0, 0]⟩]

lemma cert011UB : Cert (H ⟨𝟘, 𝟘, 𝟙, 𝟙⟩ ⟨𝟙, 𝟘, 𝟙, 𝟙⟩) br011UB = true := by
  decide +kernel

theorem nde011_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nde2 𝟘 𝟙 𝟙 q = t} (gab011UB p) := by
  simp only [nde2_eq_total]
  exact greatest_of_cert hp (by simp [br011UB]) cert011UB (by rw [br011UB]; match_branches hp)

/-! ## Theorem 3, for every index triple -/

/-- The Gabriel et al. (2023) lower bound on `NDE(a, a', a'')`. -/
def ndeLB2 (p : Bool → Bool → Bool → Bool → ℝ) : Bool → Bool → Bool → ℝ
  | 𝟘, 𝟘, 𝟘 => gabLB2 p 𝟘
  | 𝟙, 𝟘, 𝟘 => gab100LB p
  | 𝟘, 𝟙, 𝟘 => gab010LB p
  | 𝟘, 𝟘, 𝟙 => gab001LB p
  | 𝟙, 𝟙, 𝟘 => gab110LB p
  | 𝟙, 𝟘, 𝟙 => gab101LB p
  | 𝟘, 𝟙, 𝟙 => gab011LB p
  | 𝟙, 𝟙, 𝟙 => gabLB2 p 𝟙

/-- The Gabriel et al. (2023) upper bound on `NDE(a, a', a'')`. -/
def ndeUB2 (p : Bool → Bool → Bool → Bool → ℝ) : Bool → Bool → Bool → ℝ
  | 𝟘, 𝟘, 𝟘 => gabUB2 p 𝟘
  | 𝟙, 𝟘, 𝟘 => gab100UB p
  | 𝟘, 𝟙, 𝟘 => gab010UB p
  | 𝟘, 𝟘, 𝟙 => gab001UB p
  | 𝟙, 𝟙, 𝟘 => gab110UB p
  | 𝟙, 𝟘, 𝟙 => gab101UB p
  | 𝟘, 𝟙, 𝟙 => gab011UB p
  | 𝟙, 𝟙, 𝟙 => gabUB2 p 𝟙

/-- **Theorem 3, lower bound**, for every `(a, a', a'')`: under fully-joint randomization
and consistency, the sharp lower bound on `NDE(a, a', a'')` is that of Gabriel et al.
(2023). -/
theorem thm3_isLeast (hp : IsObs2 p) (a a' a'' : Bool) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nde2 a a' a'' q = t} (ndeLB2 p a a' a'') := by
  cases a <;> cases a' <;> cases a''
  · exact thm3_diag_isLeast_gab hp 𝟘
  · exact nde001_isLeast hp
  · exact nde010_isLeast hp
  · exact nde011_isLeast hp
  · exact nde100_isLeast hp
  · exact nde101_isLeast hp
  · exact nde110_isLeast hp
  · exact thm3_diag_isLeast_gab hp 𝟙

/-- **Theorem 3, upper bound**, for every `(a, a', a'')`: under fully-joint randomization
and consistency, the sharp upper bound on `NDE(a, a', a'')` is that of Gabriel et al.
(2023). -/
theorem thm3_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nde2 a a' a'' q = t} (ndeUB2 p a a' a'') := by
  cases a <;> cases a' <;> cases a''
  · exact thm3_diag_isGreatest_gab hp 𝟘
  · exact nde001_isGreatest hp
  · exact nde010_isGreatest hp
  · exact nde011_isGreatest hp
  · exact nde100_isGreatest hp
  · exact nde101_isGreatest hp
  · exact nde110_isGreatest hp
  · exact thm3_diag_isGreatest_gab hp 𝟙

/-- **Theorem 3 under partial-joint randomization `eq:Rsw2`, lower bound**, for every
`(a, a', a'')` and every allocation ratio. -/
theorem thm3_sw_isLeast (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Fsw2 p, nde2 a a' a'' (mix2 lam qq) = t} (ndeLB2 p a a' a'') := by
  rw [nde2_sw_values_eq a a' a'' hlam]; exact thm3_isLeast hp a a' a''

/-- **Theorem 3 under partial-joint randomization `eq:Rsw2`, upper bound**, for every
`(a, a', a'')` and every allocation ratio. -/
theorem thm3_sw_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Fsw2 p, nde2 a a' a'' (mix2 lam qq) = t} (ndeUB2 p a a' a'') := by
  rw [nde2_sw_values_eq a a' a'' hlam]; exact thm3_isGreatest hp a a' a''

/-- **Theorem 3 under total randomization `totR2`, lower bound**, for every
`(a, a', a'')` and every allocation ratio. -/
theorem thm3_tot_isLeast (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Ftot2 p, nde2 a a' a'' (mix2 lam qq) = t} (ndeLB2 p a a' a'') := by
  rw [nde2_tot_values_eq a a' a'' hlam]; exact thm3_isLeast hp a a' a''

/-- **Theorem 3 under total randomization `totR2`, upper bound**, for every
`(a, a', a'')` and every allocation ratio. -/
theorem thm3_tot_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Ftot2 p, nde2 a a' a'' (mix2 lam qq) = t} (ndeUB2 p a a' a'') := by
  rw [nde2_tot_values_eq a a' a'' hlam]; exact thm3_isGreatest hp a a' a''

/-! ## Result 5, for every `(a_m, a_l)` -/

/-- **Result 5, lower bound**, for every `(a_m, a_l)`: under fully-joint randomization,
consistency, determinism and the individual-level exclusions `ILsep2`, the sharp lower
bound on `SDE(a_m, a_l)` is the Gabriel et al. (2023) bound for `NDE(a_l, a_m, a_l)`. -/
theorem res5_all_isLeast (hp : IsObs2 p) (am al : Bool) :
    IsLeast {t | ∃ Q ∈ FjointX2 p, sde2 am al Q = t} (ndeLB2 p al am al) := by
  rw [sde2_values_eq]; exact thm3_isLeast hp al am al

/-- **Result 5 under partial-joint randomization, lower bound**, for every `(a_m, a_l)`. -/
theorem res5_all_sw_isLeast (hp : IsObs2 p) (am al : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FswX2 p, sde2 am al (mixX2 lam QQ) = t} (ndeLB2 p al am al) := by
  rw [sde2_sw_values_eq am al hlam]; exact thm3_isLeast hp al am al

/-- **Result 5, upper bound**, for every `(a_m, a_l)`: under fully-joint randomization,
consistency, determinism and the individual-level exclusions `ILsep2`, the sharp upper
bound on `SDE(a_m, a_l)` is the Gabriel et al. (2023) bound for `NDE(a_l, a_m, a_l)`. -/
theorem res5_all_isGreatest (hp : IsObs2 p) (am al : Bool) :
    IsGreatest {t | ∃ Q ∈ FjointX2 p, sde2 am al Q = t} (ndeUB2 p al am al) := by
  rw [sde2_values_eq]; exact thm3_isGreatest hp al am al

/-- **Result 5 under partial-joint randomization, upper bound**, for every `(a_m, a_l)`. -/
theorem res5_all_sw_isGreatest (hp : IsObs2 p) (am al : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FswX2 p, sde2 am al (mixX2 lam QQ) = t} (ndeUB2 p al am al) := by
  rw [sde2_sw_values_eq am al hlam]; exact thm3_isGreatest hp al am al

end Setting2
end SeparableBounds
