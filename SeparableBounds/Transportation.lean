import Mathlib

/-!
# A northwest-corner transportation plan

The attainment half of the sharp bounds needs, for each observed law, an
explicit feasible response-type distribution achieving the bound.  The
construction in `SeparableBounds.Witness` builds one out of a *transportation
plan*: a nonnegative `4 × 4` array with prescribed row and column sums.

This file provides such a plan together with the two facts needed about it.  The
plan is the classical northwest-corner rule, written here in the geometric form
that makes its margins transparent: lay the row masses out as consecutive
intervals along `[0, T]`, do the same for the column masses, and let the mass in
cell `(i, j)` be the length of the overlap of the `i`-th row interval with the
`j`-th column interval.  Row sums and column sums are then immediate, because
each family of intervals tiles `[0, T]`.

The same picture gives the extra fact the witness needs (`ov_add_ov`): merging
two adjacent rows adds their overlaps with any fixed column.
-/

namespace SeparableBounds.NWC

open Finset

/-- The length of the overlap of the intervals `[A, B]` and `[x, y]`. -/
def ov (A B x y : ℝ) : ℝ := max 0 (min B y - max A x)

lemma ov_nonneg (A B x y : ℝ) : 0 ≤ ov A B x y := le_max_left _ _

lemma ov_comm (A B x y : ℝ) : ov A B x y = ov x y A B := by
  unfold ov; rw [min_comm B y, max_comm A x]

/-- Overlap with a fixed interval, read as the increment of a monotone function
of the second interval's right endpoint.  This is what makes the row sums
telescope. -/
lemma ov_eq_diff {A B x y : ℝ} (hAB : A ≤ B) (hxy : x ≤ y) :
    ov A B x y = min (max y A) B - min (max x A) B := by
  simp only [ov, max_def, min_def]
  split_ifs <;> linarith

/-- Two adjacent intervals overlap a fixed interval in a total equal to the
overlap of their union. -/
lemma ov_add_ov {A B C x y : ℝ} (hAB : A ≤ B) (hBC : B ≤ C) (hxy : x ≤ y) :
    ov A B x y + ov B C x y = ov A C x y := by
  simp only [ov, max_def, min_def]
  split_ifs <;> linarith

/-- Explicit value of the overlap when the intervals are known to meet. -/
lemma ov_eq_of_le {A B x y : ℝ} (h : max A x ≤ min B y) :
    ov A B x y = min B y - max A x := max_eq_right (by linarith)

/-! ### Cumulative sums -/

/-- `cum f i = f 0 + ⋯ + f (i-1)`. -/
def cum (f : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ range i, f k

@[simp] lemma cum_zero (f : ℕ → ℝ) : cum f 0 = 0 := by simp [cum]

lemma cum_succ (f : ℕ → ℝ) (i : ℕ) : cum f (i + 1) = cum f i + f i := by
  simp [cum, Finset.sum_range_succ]

lemma cum_mono {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) : Monotone (cum f) := by
  intro i j hij
  simp only [cum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hf k
  exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk) hij)

lemma cum_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (i : ℕ) : 0 ≤ cum f i := by
  simpa using cum_mono hf (Nat.zero_le i)

/-! ### The plan -/

/-- The northwest-corner transportation plan with row masses `f` and column
masses `c`: the mass in cell `(i, j)` is the overlap of the `i`-th row interval
with the `j`-th column interval. -/
def plan (f c : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ov (cum f i) (cum f (i + 1)) (cum c j) (cum c (j + 1))

lemma plan_nonneg (f c : ℕ → ℝ) (i j : ℕ) : 0 ≤ plan f c i j := ov_nonneg _ _ _ _

lemma plan_comm (f c : ℕ → ℝ) (i j : ℕ) : plan f c i j = plan c f j i := by
  simp [plan, ov_comm]

/-- The `i`-th row of the plan sums to `f i`. -/
lemma plan_row_sum {f c : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hc : ∀ k, 0 ≤ c k) {m n i : ℕ}
    (htot : cum f m = cum c n) (hi : i < m) :
    ∑ j ∈ range n, plan f c i j = f i := by
  have hmf : Monotone (cum f) := cum_mono hf
  have hmc : Monotone (cum c) := cum_mono hc
  set u : ℕ → ℝ := fun j => min (max (cum c j) (cum f i)) (cum f (i + 1)) with hu
  have key : ∀ j ∈ range n, plan f c i j = u (j + 1) - u j := by
    intro j _
    simpa [plan, hu, max_comm] using
      ov_eq_diff (hmf (Nat.le_succ i)) (hmc (Nat.le_succ j))
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub u n]
  have h0 : u 0 = cum f i := by
    simp only [hu, cum_zero, max_comm (0 : ℝ)]
    rw [max_eq_left (cum_nonneg hf i), min_eq_left (hmf (Nat.le_succ i))]
  have hn : u n = cum f (i + 1) := by
    have : cum f (i + 1) ≤ cum c n := by rw [← htot]; exact hmf hi
    simp only [hu]
    rw [max_eq_left (le_trans (hmf (Nat.le_succ i)) this), min_eq_right this]
  rw [h0, hn, cum_succ]; ring

/-- The `j`-th column of the plan sums to `c j`. -/
lemma plan_col_sum {f c : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hc : ∀ k, 0 ≤ c k) {m n j : ℕ}
    (htot : cum f m = cum c n) (hj : j < n) :
    ∑ i ∈ range m, plan f c i j = c j := by
  simp only [plan_comm f c]
  exact plan_row_sum hc hf htot.symm hj

end SeparableBounds.NWC
