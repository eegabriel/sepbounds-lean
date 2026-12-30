import SeparableBounds.Programs
import SeparableBounds.Transportation

/-!
# An explicit optimal response-type distribution

This file carries out the attainment half of the sharp bounds of Theorem 1.  For
each observed law `p`, each arm `a` and each Boolean `w₀` it constructs a
*single* feasible response-type distribution `wq p a w₀ ∈ Fjoint p` and computes
the cross-world probability `Pr{Y(a, M(a')) = 1}` that it realizes, where
`a' = 1 - a`.

## The construction

Write `X = M(a')`, `U = Y(a', X)`, `Z = M(a)`, `W = Y(a, Z)` and
`V = Y(a, X)`.  Consistency identifies the joint law of `(X, U)` from arm `a'`
and the joint law of `(Z, W)` from arm `a`; nothing ties the two together.  Since
`Y(a, M(a')) = W` when `X = Z` and is the free coordinate `V` otherwise,

`Pr{Y(a, M(a')) = 1} = Pr(X = Z, W = 1) + Pr(X ≠ Z, V = 1)`,

so the extremes of the cross-world probability are obtained by coupling arm `a'`
with arm `a` so as to make `Pr(X = Z, W = w₀)` as small as possible, and setting
the free coordinate `V` to the constant `1 - w₀`.

The coupling is the northwest-corner plan of `SeparableBounds.NWC` on the `4 × 4`
grid of `(X, U)` cells against `(Z, W)` cells, with the rows listed so that the
two `X = 0` rows come first and the columns listed as

`(Z,W) = (1, w₀), (0, 1-w₀), (1, 1-w₀), (0, w₀)`,

which pushes the column `(1, w₀)` to the far left — inside the `X = 0` block —
and the column `(0, w₀)` to the far right, inside the `X = 1` block.  The only
mass landing on a cell with `X = Z` and `W = w₀` is therefore whatever spills out
of those two blocks, namely

`max{0, Pr(Z=1, W=w₀) - Pr(X=0)} + max{0, Pr(Z=0, W=w₀) - Pr(X=1)}`,

and since the two excesses cannot be positive at once this is exactly the
three-term maximum appearing in the Sjölander bounds.
-/

namespace SeparableBounds

open Finset NWC

/-! ### Expanding the `4 × 4` sums -/

private lemma sum_range_four (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ range 4, ∑ j ∈ range 4, F i j =
      F 0 0 + F 0 1 + F 0 2 + F 0 3 + (F 1 0 + F 1 1 + F 1 2 + F 1 3)
      + (F 2 0 + F 2 1 + F 2 2 + F 2 3) + (F 3 0 + F 3 1 + F 3 2 + F 3 3) := by
  simp [Finset.sum_range_succ]

private lemma sum_range_four' (F : ℕ → ℝ) :
    ∑ j ∈ range 4, F j = F 0 + F 1 + F 2 + F 3 := by
  simp [Finset.sum_range_succ]

/-! ### Pushing a plan forward along an injection into `RT` -/

private lemma sum_push (g : RT → ℝ) (ρ : ℕ → ℕ → RT) (s : ℕ → ℕ → ℝ) (m n : ℕ) :
    ∑ r : RT, g r * (∑ i ∈ range m, ∑ j ∈ range n, if ρ i j = r then s i j else 0)
      = ∑ i ∈ range m, ∑ j ∈ range n, g (ρ i j) * s i j := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp

private lemma sum_push_mem (C : Finset RT) (ρ : ℕ → ℕ → RT) (s : ℕ → ℕ → ℝ) (m n : ℕ) :
    ∑ r ∈ C, (∑ i ∈ range m, ∑ j ∈ range n, if ρ i j = r then s i j else 0)
      = ∑ i ∈ range m, ∑ j ∈ range n, if ρ i j ∈ C then s i j else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp

/-! ### The two index orders -/

/-- Row index of the plan: the `(X, U) = (M(a'), Y(a', M(a')))` cells, with the
two `X = 0` cells first. -/
def rowIdx : ℕ → Bool × Bool
  | 0 => (𝟘, 𝟘)
  | 1 => (𝟘, 𝟙)
  | 2 => (𝟙, 𝟘)
  | _ => (𝟙, 𝟙)

/-- Column index of the plan: the `(Z, W) = (M(a), Y(a, M(a)))` cells, ordered so
that the two cells with `W = w₀` sit at the two ends. -/
def colIdx (w₀ : Bool) : ℕ → Bool × Bool
  | 0 => (𝟙, w₀)
  | 1 => (𝟘, !w₀)
  | 2 => (𝟙, !w₀)
  | _ => (𝟘, w₀)

/-- Row masses: `Pr(M = x, Y = u ∣ A = a')`. -/
def rowMass (p : Bool → Bool → Bool → ℝ) (a' : Bool) (k : ℕ) : ℝ :=
  p a' (rowIdx k).1 (rowIdx k).2

/-- Column masses: `Pr(M = z, Y = w ∣ A = a)`. -/
def colMass (p : Bool → Bool → Bool → ℝ) (a w₀ : Bool) (k : ℕ) : ℝ :=
  p a (colIdx w₀ k).1 (colIdx w₀ k).2

@[simp] lemma rowIdx_zero : rowIdx 0 = (𝟘, 𝟘) := rfl
@[simp] lemma rowIdx_one : rowIdx 1 = (𝟘, 𝟙) := rfl
@[simp] lemma rowIdx_two : rowIdx 2 = (𝟙, 𝟘) := rfl
@[simp] lemma rowIdx_three : rowIdx 3 = (𝟙, 𝟙) := rfl

@[simp] lemma colIdx_zero (w₀ : Bool) : colIdx w₀ 0 = (𝟙, w₀) := rfl
@[simp] lemma colIdx_one (w₀ : Bool) : colIdx w₀ 1 = (𝟘, !w₀) := rfl
@[simp] lemma colIdx_two (w₀ : Bool) : colIdx w₀ 2 = (𝟙, !w₀) := rfl
@[simp] lemma colIdx_three (w₀ : Bool) : colIdx w₀ 3 = (𝟘, w₀) := rfl

variable {p : Bool → Bool → Bool → ℝ}

lemma rowMass_nonneg (hp : IsObs p) (a' : Bool) (k : ℕ) : 0 ≤ rowMass p a' k :=
  hp.nonneg _ _ _

lemma colMass_nonneg (hp : IsObs p) (a w₀ : Bool) (k : ℕ) : 0 ≤ colMass p a w₀ k :=
  hp.nonneg _ _ _

/-- The four observed cells of one arm sum to one. -/
lemma total_expand (hp : IsObs p) (a : Bool) :
    p a 𝟘 𝟘 + p a 𝟘 𝟙 + p a 𝟙 𝟘 + p a 𝟙 𝟙 = 1 := by
  have := hp.total a
  rw [Fintype.sum_bool] at this
  simp only [Fintype.sum_bool] at this
  linarith

lemma rowMass_total (hp : IsObs p) (a' : Bool) : cum (rowMass p a') 4 = 1 := by
  have h : cum (rowMass p a') 4
      = rowMass p a' 0 + rowMass p a' 1 + rowMass p a' 2 + rowMass p a' 3 := by
    simp [cum, Finset.sum_range_succ]
  rw [h]
  simp only [rowMass, rowIdx_zero, rowIdx_one, rowIdx_two, rowIdx_three]
  linarith [total_expand hp a']

lemma colMass_total (hp : IsObs p) (a w₀ : Bool) : cum (colMass p a w₀) 4 = 1 := by
  have h : cum (colMass p a w₀) 4
      = colMass p a w₀ 0 + colMass p a w₀ 1 + colMass p a w₀ 2 + colMass p a w₀ 3 := by
    simp [cum, Finset.sum_range_succ]
  rw [h]
  simp only [colMass, colIdx_zero, colIdx_one, colIdx_two, colIdx_three]
  cases w₀ <;> simp only [Bool.not_false, Bool.not_true] <;> linarith [total_expand hp a]

/-- The first two rows carry the mass `Pr(M = 0 ∣ A = a')`. -/
lemma rowMass_cum_two (a' : Bool) : cum (rowMass p a') 2 = pM p a' 𝟘 := by
  simp only [cum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, rowMass,
    rowIdx_zero, rowIdx_one, pM, Fintype.sum_bool]
  ring

/-- The first column carries the mass `Pr(M = 1, Y = w₀ ∣ A = a)`. -/
lemma colMass_cum_one (a w₀ : Bool) : cum (colMass p a w₀) 1 = p a 𝟙 w₀ := by
  simp [cum, colMass, colIdx]

/-- The first three columns carry everything but `Pr(M = 0, Y = w₀ ∣ A = a)`. -/
lemma colMass_cum_three (hp : IsObs p) (a w₀ : Bool) :
    cum (colMass p a w₀) 3 = 1 - p a 𝟘 w₀ := by
  have h4 := colMass_total hp a w₀
  rw [show (4 : ℕ) = 3 + 1 from rfl, cum_succ] at h4
  have : colMass p a w₀ 3 = p a 𝟘 w₀ := by simp [colMass, colIdx]
  linarith [h4, this]

/-! ### The lift to response types -/

/-- The response type realized by the plan cell `((x, u), (z, w))`: in arm `a'`
it has `M = x` and `Y = u`, in arm `a` it has `M = z` and `Y = w`, and the single
remaining free coordinate `Y(a, 1-z)` is set to `v`. -/
def lift (a v x u z w : Bool) : RT where
  M := fun b => if b = a then z else x
  Y := fun b m => if b = a then (if m = z then w else v) else (if m = x then u else 𝟘)

@[simp] lemma lift_M_self (a v x u z w : Bool) : (lift a v x u z w).M a = z := by simp [lift]

@[simp] lemma lift_M_other (a v x u z w : Bool) : (lift a v x u z w).M (!a) = x := by
  cases a <;> simp [lift]

lemma lift_mem_obsCell_self (a v x u z w m y : Bool) :
    lift a v x u z w ∈ obsCell a m y ↔ (z = m ∧ w = y) := by
  simp only [obsCell, Finset.mem_filter, Finset.mem_univ, true_and, lift_M_self]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [lift] at h2
    rw [if_pos h1.symm] at h2
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [lift]
    rw [if_pos h1.symm]
    exact h2

lemma lift_mem_obsCell_other (a v x u z w m y : Bool) :
    lift a v x u z w ∈ obsCell (!a) m y ↔ (x = m ∧ u = y) := by
  simp only [obsCell, Finset.mem_filter, Finset.mem_univ, true_and, lift_M_other]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases a <;> simp only [lift] at h2 <;> rw [if_pos h1.symm] at h2 <;> exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases a <;> simp only [lift] <;> rw [if_pos h1.symm] <;> exact h2

lemma cwCoeff_lift (a v x u z w : Bool) :
    cwCoeff a (!a) (lift a v x u z w)
      = if (if x = z then w else v) = 𝟙 then (1 : ℝ) else 0 := by
  unfold cwCoeff
  rw [lift_M_other]
  simp [lift]

/-! ### The witness -/

/-- The plan cell `(i, j)` pushed into `RT`. -/
def wρ (a w₀ : Bool) (i j : ℕ) : RT :=
  lift a (!w₀) (rowIdx i).1 (rowIdx i).2 (colIdx w₀ j).1 (colIdx w₀ j).2

/-- The plan itself. -/
def wplan (p : Bool → Bool → Bool → ℝ) (a w₀ : Bool) (i j : ℕ) : ℝ :=
  plan (rowMass p (!a)) (colMass p a w₀) i j

/-- The witness response-type distribution: the northwest-corner coupling of the
two arms, pushed forward into `RT`. -/
def wq (p : Bool → Bool → Bool → ℝ) (a w₀ : Bool) : RT → ℝ := fun r =>
  ∑ i ∈ range 4, ∑ j ∈ range 4, if wρ a w₀ i j = r then wplan p a w₀ i j else 0

lemma wplan_nonneg (a w₀ : Bool) (i j : ℕ) : 0 ≤ wplan p a w₀ i j := plan_nonneg _ _ _ _

lemma wq_nonneg (a w₀ : Bool) (r : RT) : 0 ≤ wq p a w₀ r :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by
    by_cases h : wρ a w₀ i j = r <;> simp [h, wplan_nonneg]

lemma wplan_total (hp : IsObs p) (a w₀ : Bool) :
    ∑ i ∈ range 4, ∑ j ∈ range 4, wplan p a w₀ i j = 1 := by
  have h : ∀ i ∈ range 4, ∑ j ∈ range 4, wplan p a w₀ i j = rowMass p (!a) i := by
    intro i hi
    exact plan_row_sum (rowMass_nonneg hp _) (colMass_nonneg hp _ _)
      ((rowMass_total hp (!a)).trans (colMass_total hp a w₀).symm) (Finset.mem_range.1 hi)
  rw [Finset.sum_congr rfl h]
  simpa [cum] using rowMass_total hp (!a)

lemma wq_sum_one (hp : IsObs p) (a w₀ : Bool) : ∑ r, wq p a w₀ r = 1 := by
  unfold wq
  have h := sum_push (fun _ : RT => (1 : ℝ)) (wρ a w₀) (wplan p a w₀) 4 4
  simp only [one_mul] at h
  rw [h]
  exact wplan_total hp a w₀

lemma wq_obs_self (hp : IsObs p) (a w₀ m y : Bool) : obs (wq p a w₀) a m y = p a m y := by
  have hcol : ∀ j ∈ range 4, ∑ i ∈ range 4, wplan p a w₀ i j = colMass p a w₀ j := by
    intro j hj
    exact plan_col_sum (rowMass_nonneg hp _) (colMass_nonneg hp _ _)
      ((rowMass_total hp (!a)).trans (colMass_total hp a w₀).symm) (Finset.mem_range.1 hj)
  simp only [obs, wq]
  rw [sum_push_mem]
  simp only [wρ, lift_mem_obsCell_self]
  rw [Finset.sum_comm]
  have : ∀ j ∈ range 4,
      (∑ i ∈ range 4, if (colIdx w₀ j).1 = m ∧ (colIdx w₀ j).2 = y then wplan p a w₀ i j else 0)
        = if (colIdx w₀ j).1 = m ∧ (colIdx w₀ j).2 = y then colMass p a w₀ j else 0 := by
    intro j hj
    by_cases h : (colIdx w₀ j).1 = m ∧ (colIdx w₀ j).2 = y
    · simp only [if_pos h]; exact hcol j hj
    · simp [h]
  rw [Finset.sum_congr rfl this, sum_range_four']
  cases w₀ <;> cases m <;> cases y <;> simp [colIdx, colMass]

lemma wq_obs_other (hp : IsObs p) (a w₀ m y : Bool) :
    obs (wq p a w₀) (!a) m y = p (!a) m y := by
  have hrow : ∀ i ∈ range 4, ∑ j ∈ range 4, wplan p a w₀ i j = rowMass p (!a) i := by
    intro i hi
    exact plan_row_sum (rowMass_nonneg hp _) (colMass_nonneg hp _ _)
      ((rowMass_total hp (!a)).trans (colMass_total hp a w₀).symm) (Finset.mem_range.1 hi)
  simp only [obs, wq]
  rw [sum_push_mem]
  simp only [wρ, lift_mem_obsCell_other]
  have : ∀ i ∈ range 4,
      (∑ j ∈ range 4, if (rowIdx i).1 = m ∧ (rowIdx i).2 = y then wplan p a w₀ i j else 0)
        = if (rowIdx i).1 = m ∧ (rowIdx i).2 = y then rowMass p (!a) i else 0 := by
    intro i hi
    by_cases h : (rowIdx i).1 = m ∧ (rowIdx i).2 = y
    · simp only [if_pos h]; exact hrow i hi
    · simp [h]
  rw [Finset.sum_congr rfl this, sum_range_four']
  cases m <;> cases y <;> simp [rowIdx, rowMass]

lemma wq_mem_Fjoint (hp : IsObs p) (a w₀ : Bool) : wq p a w₀ ∈ Fjoint p := by
  refine ⟨wq_nonneg a w₀, wq_sum_one hp a w₀, fun a₀ m y => ?_⟩
  rcases show a₀ = a ∨ a₀ = !a by cases a₀ <;> cases a <;> simp with h | h
  · rw [h]; exact wq_obs_self hp a w₀ m y
  · rw [h]; exact wq_obs_other hp a w₀ m y


/-! ### Elementary bounds on the observed cells -/

lemma cell_le_one (hp : IsObs p) (a m y : Bool) : p a m y ≤ 1 := by
  have ht := total_expand hp a
  have h00 := hp.nonneg a 𝟘 𝟘
  have h01 := hp.nonneg a 𝟘 𝟙
  have h10 := hp.nonneg a 𝟙 𝟘
  have h11 := hp.nonneg a 𝟙 𝟙
  cases m <;> cases y <;> linarith

lemma two_cells_le_one (hp : IsObs p) (a w : Bool) : p a 𝟙 w + p a 𝟘 w ≤ 1 := by
  have ht := total_expand hp a
  have h00 := hp.nonneg a 𝟘 𝟘
  have h01 := hp.nonneg a 𝟘 𝟙
  have h10 := hp.nonneg a 𝟙 𝟘
  have h11 := hp.nonneg a 𝟙 𝟙
  cases w <;> linarith

/-! ### The value attained

`wS p a w₀` is the plan's mass on the cells with `X = Z` and `W = w₀`: the four
cells `(2,0), (3,0)` (the `X = 1` rows against the first column, `(Z,W) = (1,w₀)`)
and `(0,3), (1,3)` (the `X = 0` rows against the last column, `(Z,W) = (0,w₀)`). -/

/-- The plan's mass on `{X = Z, W = w₀}`. -/
def wS (p : Bool → Bool → Bool → ℝ) (a w₀ : Bool) : ℝ :=
  wplan p a w₀ 2 0 + wplan p a w₀ 3 0 + wplan p a w₀ 0 3 + wplan p a w₀ 1 3

/-- Closed form for the plan's mass on `{X = Z, W = w₀}`: only what spills out of
the two blocks of rows lands there. -/
lemma wS_eq (hp : IsObs p) (a w₀ : Bool) :
    wS p a w₀ = max 0 (p a 𝟙 w₀ - pM p (!a) 𝟘) + max 0 (p a 𝟘 w₀ - pM p (!a) 𝟙) := by
  set f := rowMass p (!a) with hf
  set c := colMass p a w₀ with hc
  have hfn : ∀ k, 0 ≤ f k := rowMass_nonneg hp _
  have hcn : ∀ k, 0 ≤ c k := colMass_nonneg hp _ _
  have hmf : Monotone (cum f) := cum_mono hfn
  have hmc : Monotone (cum c) := cum_mono hcn
  have hf2 : cum f 2 = pM p (!a) 𝟘 := rowMass_cum_two (!a)
  have hf4 : cum f 4 = 1 := rowMass_total hp (!a)
  have hc0 : cum c 0 = 0 := cum_zero c
  have hc1 : cum c 1 = p a 𝟙 w₀ := colMass_cum_one a w₀
  have hc3 : cum c 3 = 1 - p a 𝟘 w₀ := colMass_cum_three hp a w₀
  have hc4 : cum c 4 = 1 := colMass_total hp a w₀
  have hpM0 : 0 ≤ pM p (!a) 𝟘 := pM_nonneg hp _ _
  have hpMsum : pM p (!a) 𝟘 + pM p (!a) 𝟙 = 1 := pM_add_pM hp _
  have hpM1 : 0 ≤ pM p (!a) 𝟙 := pM_nonneg hp _ _
  -- the `X = 1` rows against the first column
  have e1 : wplan p a w₀ 2 0 + wplan p a w₀ 3 0 = ov (cum f 2) (cum f 4) (cum c 0) (cum c 1) := by
    simpa [wplan, plan, hf, hc] using
      ov_add_ov (hmf (by norm_num : (2:ℕ) ≤ 3)) (hmf (by norm_num : (3:ℕ) ≤ 4))
        (hmc (by norm_num : (0:ℕ) ≤ 1))
  -- the `X = 0` rows against the last column
  have e2 : wplan p a w₀ 0 3 + wplan p a w₀ 1 3 = ov (cum f 0) (cum f 2) (cum c 3) (cum c 4) := by
    simpa [wplan, plan, hf, hc] using
      ov_add_ov (hmf (by norm_num : (0:ℕ) ≤ 1)) (hmf (by norm_num : (1:ℕ) ≤ 2))
        (hmc (by norm_num : (3:ℕ) ≤ 4))
  have v1 : ov (cum f 2) (cum f 4) (cum c 0) (cum c 1) = max 0 (p a 𝟙 w₀ - pM p (!a) 𝟘) := by
    rw [ov, hf2, hf4, hc0, hc1, max_eq_left hpM0,
      min_eq_right (cell_le_one hp a 𝟙 w₀)]
  have v2 : ov (cum f 0) (cum f 2) (cum c 3) (cum c 4) = max 0 (p a 𝟘 w₀ - pM p (!a) 𝟙) := by
    have h1 : (0 : ℝ) ≤ 1 - p a 𝟘 w₀ := by linarith [cell_le_one hp a 𝟘 w₀]
    have h2 : pM p (!a) 𝟘 ≤ 1 := by linarith
    rw [ov, cum_zero, hf2, hc3, hc4, max_eq_right h1, min_eq_left h2]
    congr 1
    linarith
  rw [wS, show wplan p a w₀ 2 0 + wplan p a w₀ 3 0 + wplan p a w₀ 0 3 + wplan p a w₀ 1 3
      = (wplan p a w₀ 2 0 + wplan p a w₀ 3 0) + (wplan p a w₀ 0 3 + wplan p a w₀ 1 3) by ring,
    e1, e2, v1, v2]

/-- `max 0 A + max 0 B = max 0 (max A B)` when `A` and `B` cannot both be
positive.  This is what turns the two spill terms into the three-term maximum of
the Sjölander bounds. -/
lemma max_add_max {A B : ℝ} (h : A + B ≤ 0) :
    max 0 A + max 0 B = max 0 (max A B) := by
  rcases le_total A 0 with hA | hA
  · rcases le_total B 0 with hB | hB
    · rw [max_eq_left hA, max_eq_left hB, max_eq_left (le_trans (max_le hA hB) le_rfl)]
      ring
    · have hA' : A ≤ B := le_trans hA hB
      rw [max_eq_left hA, max_eq_right hB, max_eq_right hA', max_eq_right hB]
      ring
  · have hB : B ≤ 0 := by linarith
    have hBA : B ≤ A := le_trans hB hA
    rw [max_eq_right hA, max_eq_left hB, max_eq_left hBA, max_eq_right hA]
    ring

/-- The cross-world probability realized by the witness. -/
lemma cw_wq (hp : IsObs p) (a w₀ : Bool) :
    cw a (!a) (wq p a w₀) = if w₀ = 𝟙 then wS p a w₀ else 1 - wS p a w₀ := by
  have hpush := sum_push (cwCoeff a (!a)) (wρ a w₀) (wplan p a w₀) 4 4
  have hval : cw a (!a) (wq p a w₀)
      = ∑ i ∈ range 4, ∑ j ∈ range 4, cwCoeff a (!a) (wρ a w₀ i j) * wplan p a w₀ i j := by
    unfold cw wq; exact hpush
  rw [hval]
  simp only [wρ, cwCoeff_lift]
  rw [sum_range_four]
  cases w₀
  · have ht := wplan_total hp a 𝟘
    rw [sum_range_four] at ht
    simp only [rowIdx_zero, rowIdx_one, rowIdx_two, rowIdx_three, colIdx_zero, colIdx_one,
      colIdx_two, colIdx_three, Bool.not_false] at *
    norm_num [wS] at *
    linarith
  · simp only [rowIdx_zero, rowIdx_one, rowIdx_two, rowIdx_three, colIdx_zero, colIdx_one,
      colIdx_two, colIdx_three, Bool.not_true]
    norm_num [wS]
    ring

end SeparableBounds
