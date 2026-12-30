import SeparableBounds.Setting2.Theorem3
import SeparableBounds.Setting2.Indirect

/-!
# The path-specific indirect effects

Section `app:indirect` of the Supplementary Materials splits the indirect effect by the path
it travels (Daniel et al. 2015):

* through `L` only, `NIE_L(a, a', a'') = Pr{Y(a, L(1), M(a', L(a''))) = 1} - Pr{Y(a, L(0), M(a', L(a''))) = 1}`;
* through `M` only, `NIE_M(a, a', a'') = Pr{Y(a, L(a'), M(1, L(a''))) = 1} - Pr{Y(a, L(a'), M(0, L(a''))) = 1}`;
* through both, `NIE_LM(a, a', a'') = Pr{Y(a, L(a'), M(a'', L(1))) = 1} - Pr{Y(a, L(a'), M(a'', L(0))) = 1}`.

In Gabriel et al. (2023) these are `NIE₁`, `NIE₂` and `NIE₁₂`, with the indices in the same
order.  The paper remarks after Theorem 3 that its argument also covers the indirect
effects, and the supplement gives their coefficient vectors in `eq:natcoeff`.  The pages below this one prove, for each of the 24 effects, that the bounds of
Gabriel et al. (2023) are sharp under each of the three randomization assumptions,
consistency and the known ordering:

* `SeparableBounds.Setting2.PathEffects.ThroughL`: `nieL_isLeast`, `nieL_isGreatest`;
* `SeparableBounds.Setting2.PathEffects.ThroughM`: `nieM_isLeast`, `nieM_isGreatest`;
* `SeparableBounds.Setting2.PathEffects.ThroughBoth`: `nieLM_isLeast`, `nieLM_isGreatest`.

The proof is that of Theorem 3, `transport_isLeast`.  One thing is new.  For 14 of the 24
effects the completeness check needs the trivial bound `-1` in the list.  The published
formulas rightly leave it out: two of their terms always add up to at least `-2`, so one
of them is at least `-1` (`least_of_cert_trivial`).

This page defines the effects and proves the decomposition of the total indirect effect
(`nie2_eq_paths`).
-/

namespace SeparableBounds
namespace Setting2

open Finset

variable {p : Bool → Bool → Bool → Bool → ℝ}

/-- The indirect effect through `L` only. -/
def nieL (a a' a'' : Bool) (q : RT2 → ℝ) : ℝ :=
  prob q (fun r => r.Y a (r.M a' (r.L a'')) (r.L 𝟙) = 𝟙)
    - prob q (fun r => r.Y a (r.M a' (r.L a'')) (r.L 𝟘) = 𝟙)

/-- The indirect effect through `M` only. -/
def nieM (a a' a'' : Bool) (q : RT2 → ℝ) : ℝ :=
  prob q (fun r => r.Y a (r.M 𝟙 (r.L a'')) (r.L a') = 𝟙)
    - prob q (fun r => r.Y a (r.M 𝟘 (r.L a'')) (r.L a') = 𝟙)

/-- The indirect effect through both `L` and `M`. -/
def nieLM (a a' a'' : Bool) (q : RT2 → ℝ) : ℝ :=
  prob q (fun r => r.Y a (r.M a'' (r.L 𝟙)) (r.L a') = 𝟙)
    - prob q (fun r => r.Y a (r.M a'' (r.L 𝟘)) (r.L a') = 𝟙)

lemma nieL_eq_total (a a' a'' : Bool) (q : RT2 → ℝ) :
    nieL a a' a'' q = total ⟨a, 𝟙, a', a''⟩ ⟨a, 𝟘, a', a''⟩ q := by
  rw [total_eq_prob]; rfl

lemma nieM_eq_total (a a' a'' : Bool) (q : RT2 → ℝ) :
    nieM a a' a'' q = total ⟨a, a', 𝟙, a''⟩ ⟨a, a', 𝟘, a''⟩ q := by
  rw [total_eq_prob]; rfl

lemma nieLM_eq_total (a a' a'' : Bool) (q : RT2 → ℝ) :
    nieLM a a' a'' q = total ⟨a, a', a'', 𝟙⟩ ⟨a, a', a'', 𝟘⟩ q := by
  rw [total_eq_prob]; rfl

/-- **The decomposition of Section `app:indirect`**:
`NIE(a) = NIE_L(a, 1, 1) + NIE_M(a, 0, 1) + NIE_LM(a, 0, 0)`. -/
theorem nie2_eq_paths (a : Bool) (q : RT2 → ℝ) :
    nie2 a q = nieL a 𝟙 𝟙 q + nieM a 𝟘 𝟙 q + nieLM a 𝟘 𝟘 q := by
  simp only [nie2, cw2, nieL, nieM, nieLM, prob]
  ring

/-! ## Lists that omit the trivial bound -/

/-- The trivial lower bound `-1`. -/
def trivialBranch : Branch := ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩

lemma eval_trivial (hp : IsObs2 p) : trivialBranch.eval p = -1 := by
  rw [trivialBranch, eval_mk hp]; push_cast; ring

/-- `least_of_cert` for a list that is complete once the trivial bound is added, and that
has two entries adding up to at least `-2`. -/
lemma least_of_cert_trivial (hp : IsObs2 p) {s t : Nested} {Bs : List Branch}
    (hc : Cert (H s t) (trivialBranch :: Bs) = true) {l : List ℝ}
    (hl : l = Bs.map fun b => b.eval p) (h2 : ∃ x ∈ l, ∃ y ∈ l, -2 ≤ x + y) :
    IsLeast {z | ∃ q ∈ Fjoint2 p, total s t q = z} (maxOf l) := by
  have h := least_of_cert hp (by simp) hc (l := -1 :: l) (by
    rw [List.map_cons, eval_trivial hp, hl])
  obtain ⟨x, hx, y, hy, hxy⟩ := h2
  have hx' := le_maxOf hx
  have hy' := le_maxOf hy
  have e : maxOf (-1 :: l) = maxOf l := by
    cases l with
    | nil => simp at hx
    | cons a l => rw [maxOf]; exact max_eq_right (by linarith)
  rwa [e] at h

lemma greatest_of_cert_trivial (hp : IsObs2 p) {s t : Nested} {Bs : List Branch}
    (hc : Cert (H t s) (trivialBranch :: Bs) = true) {l : List ℝ}
    (hl : (l.map fun x => -x) = Bs.map fun b => b.eval p)
    (h2 : ∃ x ∈ l, ∃ y ∈ l, x + y ≤ 2) :
    IsGreatest {z | ∃ q ∈ Fjoint2 p, total s t q = z} (minOf l) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h2
  exact greatest_of_least (least_of_cert_trivial hp hc hl
    ⟨-x, List.mem_map.2 ⟨x, hx, rfl⟩, -y, List.mem_map.2 ⟨y, hy, rfl⟩, by linarith⟩)

/-- Bound the sum of two printed terms, from nonnegativity and each arm summing to one. -/
syntax "pair_bound" ident : tactic
macro_rules
  | `(tactic| pair_bound $hp) => `(tactic|
      (have n := ($hp).nonneg
       have h0 := total_expand2 $hp 𝟘
       have h1 := total_expand2 $hp 𝟙
       linarith [n 𝟘 𝟘 𝟘 𝟘, n 𝟘 𝟘 𝟘 𝟙, n 𝟘 𝟘 𝟙 𝟘, n 𝟘 𝟘 𝟙 𝟙, n 𝟘 𝟙 𝟘 𝟘, n 𝟘 𝟙 𝟘 𝟙, n 𝟘 𝟙 𝟙 𝟘,
         n 𝟘 𝟙 𝟙 𝟙, n 𝟙 𝟘 𝟘 𝟘, n 𝟙 𝟘 𝟘 𝟙, n 𝟙 𝟘 𝟙 𝟘, n 𝟙 𝟘 𝟙 𝟙, n 𝟙 𝟙 𝟘 𝟘, n 𝟙 𝟙 𝟘 𝟙,
         n 𝟙 𝟙 𝟙 𝟘, n 𝟙 𝟙 𝟙 𝟙]))

end Setting2
end SeparableBounds
