import SeparableBounds.Basic

/-!
# Matching printed bound displays with the min-overlap forms

The printed bounds of the Supplementary Materials (Section `app:bounds`) are
maxima or minima of several linear forms in the observed probabilities.  The
library states its bounds in min-overlap form, which has the same number of
branches.  The two agree branch by branch, but only modulo the constraints that
each arm's probabilities sum to one, and the branches come in a different order.

`branch_eq` proves such an identity.  It splits `≤` in both directions into one
goal per branch on the side where that is safe (`max_le`, `le_min`), then
searches the other side for a branch that `linarith` can match, using the
normalization hypotheses in context.
-/

namespace SeparableBounds

/-- Search a `max`/`min` tree for a branch that `linarith` closes. -/
syntax "pick_branch" : tactic
macro_rules
  | `(tactic| pick_branch) => `(tactic| first
      | (apply le_max_of_le_left; pick_branch)
      | (apply le_max_of_le_right; pick_branch)
      | (apply min_le_of_left_le; pick_branch)
      | (apply min_le_of_right_le; pick_branch)
      | linarith)

/-- Prove that two `max` trees, or two `min` trees, of linear forms are equal,
when every branch of each equals some branch of the other modulo the hypotheses
in context. -/
syntax "branch_eq" : tactic
macro_rules
  | `(tactic| branch_eq) => `(tactic|
      (apply le_antisymm <;> (repeat' first | apply max_le | apply le_min) <;> pick_branch))

/-! Rewrites that push an outer shift into a `max` tree, or turn `c - max` into a
`min` tree. -/

lemma bmax_sub (a b c : ℝ) : max a b - c = max (a - c) (b - c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, max_eq_left (by linarith)]

lemma bsub_max (c a b : ℝ) : c - max a b = min (c - a) (c - b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

lemma bsub_sub (k d c : ℝ) : k - d - c = (k - c) - d := by ring

lemma bsub_one_sub (c d : ℝ) : c - (1 - d) = d - (1 - c) := by ring

/-! ## Sharp bounds through an affine change of estimand

An indirect effect is an identified probability minus or plus a cross-world
probability.  On a feasible set where that identity holds, sharp bounds on the
cross-world probability give sharp bounds on the effect. -/

section Affine

variable {E : Type*} {F : Set E} {f g : E → ℝ} {b c : ℝ}

lemma isLeast_shift (hfg : ∀ q ∈ F, f q = g q - c) (h : IsLeast {t | ∃ q ∈ F, g q = t} b) :
    IsLeast {t | ∃ q ∈ F, f q = t} (b - c) := by
  obtain ⟨⟨q, hq, hv⟩, hlb⟩ := h
  refine ⟨⟨q, hq, by rw [hfg q hq, hv]⟩, ?_⟩
  rintro t ⟨q', hq', rfl⟩
  have := hlb ⟨q', hq', rfl⟩
  rw [hfg q' hq']; linarith

lemma isGreatest_shift (hfg : ∀ q ∈ F, f q = g q - c)
    (h : IsGreatest {t | ∃ q ∈ F, g q = t} b) : IsGreatest {t | ∃ q ∈ F, f q = t} (b - c) := by
  obtain ⟨⟨q, hq, hv⟩, hub⟩ := h
  refine ⟨⟨q, hq, by rw [hfg q hq, hv]⟩, ?_⟩
  rintro t ⟨q', hq', rfl⟩
  have := hub ⟨q', hq', rfl⟩
  rw [hfg q' hq']; linarith

lemma isLeast_flip (hfg : ∀ q ∈ F, f q = c - g q) (h : IsGreatest {t | ∃ q ∈ F, g q = t} b) :
    IsLeast {t | ∃ q ∈ F, f q = t} (c - b) := by
  obtain ⟨⟨q, hq, hv⟩, hub⟩ := h
  refine ⟨⟨q, hq, by rw [hfg q hq, hv]⟩, ?_⟩
  rintro t ⟨q', hq', rfl⟩
  have := hub ⟨q', hq', rfl⟩
  rw [hfg q' hq']; linarith

lemma isGreatest_flip (hfg : ∀ q ∈ F, f q = c - g q) (h : IsLeast {t | ∃ q ∈ F, g q = t} b) :
    IsGreatest {t | ∃ q ∈ F, f q = t} (c - b) := by
  obtain ⟨⟨q, hq, hv⟩, hlb⟩ := h
  refine ⟨⟨q, hq, by rw [hfg q hq, hv]⟩, ?_⟩
  rintro t ⟨q', hq', rfl⟩
  have := hlb ⟨q', hq', rfl⟩
  rw [hfg q' hq']; linarith

/-- A sharp bound transfers along a map onto a feasible set whose value is
preserved, given validity on the target. -/
lemma isLeast_of_attain {F' : Set E} {g' : E → ℝ}
    (hatt : ∃ q ∈ F', g' q = b) (hval : ∀ q ∈ F', b ≤ g' q) :
    IsLeast {t | ∃ q ∈ F', g' q = t} b :=
  ⟨hatt, by rintro t ⟨q, hq, rfl⟩; exact hval q hq⟩

lemma isGreatest_of_attain {F' : Set E} {g' : E → ℝ}
    (hatt : ∃ q ∈ F', g' q = b) (hval : ∀ q ∈ F', g' q ≤ b) :
    IsGreatest {t | ∃ q ∈ F', g' q = t} b :=
  ⟨hatt, by rintro t ⟨q, hq, rfl⟩; exact hval q hq⟩

end Affine

end SeparableBounds
