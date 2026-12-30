import SeparableBounds.Setting2.Witness
import SeparableBounds.Bridge

/-!
# The printed Gabriel et al. displays

Section `app:bounds` of the Supplementary Materials prints the sharp bounds on
`SDE(1, 1)` and `SDE(0, 0)` as five-branch maxima and minima, displays
`eq:bounds_SDE_II_1` and `eq:bounds_SDE_II_0`.  They are those of Gabriel et al.
(2023) for `NDE(1, 1, 1)` and `NDE(0, 0, 0)`.  `gabLB2` and `gabUB2` transcribe
them, with `p_{yml·a} = p a l m y`.

The library states the bounds in min-overlap form, `sdeLB2`/`sdeUB2`.  This
file proves the two forms equal for every observed law (`gabLB2_eq`,
`gabUB2_eq`).  Each printed branch equals one min-overlap branch, modulo the
constraint that each arm's probabilities sum to one.  It then restates
Theorem 3 at `a = a' = a''`, Result 5 at `a_m = a_l`, and Theorem 4 with the
printed displays.
-/

namespace SeparableBounds
namespace Setting2

open Finset

variable {p : Bool → Bool → Bool → Bool → ℝ}

/-- Each arm's eight cells sum to one. -/
lemma total_expand2 (hp : IsObs2 p) (a : Bool) :
    p a 𝟘 𝟘 𝟘 + p a 𝟘 𝟘 𝟙 + p a 𝟘 𝟙 𝟘 + p a 𝟘 𝟙 𝟙
      + p a 𝟙 𝟘 𝟘 + p a 𝟙 𝟘 𝟙 + p a 𝟙 𝟙 𝟘 + p a 𝟙 𝟙 𝟙 = 1 := by
  have := hp.total a
  simp only [Fintype.sum_bool] at this
  linarith

/-- The printed lower bounds `eq:bounds_SDE_II_0` (`a = 0`) and `eq:bounds_SDE_II_1` (`a = 1`). -/
def gabLB2 (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 =>
    max (max (max (max (-p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟙)
      (-2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + 2 * p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙))
      (-2 + p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘))
      (-2 + 2 * p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘))
      (-1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘)
  | 𝟙 =>
    max (max (max (max (-2 * p 𝟙 𝟘 𝟘 𝟘 - 2 * p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟙 - 2 * p 𝟙 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙)
      (-1 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙))
      (-1 - p 𝟙 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘))
      (-1 + p 𝟘 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘))
      (-p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘)

/-- The printed upper bounds `eq:bounds_SDE_II_0` (`a = 0`) and `eq:bounds_SDE_II_1` (`a = 1`). -/
def gabUB2 (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 =>
    min (min (min (min (1 + p 𝟘 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘)
      (1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙))
      (2 * p 𝟘 𝟘 𝟘 𝟘 + 2 * p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟙 + 2 * p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙))
      (p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘))
      (1 - p 𝟙 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘)
  | 𝟙 =>
    min (min (min (min (2 - p 𝟙 𝟘 𝟘 𝟘 - 2 * p 𝟙 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘)
      (2 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - 2 * p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟙))
      (p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙))
      (1 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘))
      (2 - 2 * p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘)

/-- **The printed lower bounds are the min-overlap lower bounds.** -/
theorem gabLB2_eq (hp : IsObs2 p) (a : Bool) : gabLB2 p a = sdeLB2 p a := by
  have h0 := total_expand2 hp 𝟘
  have h1 := total_expand2 hp 𝟙
  cases a
  · simp only [gabLB2, sdeLB2, ovMin2, ovDef2, ovTerm2, pK2, pY2, Fintype.sum_bool,
      Bool.not_true, bmax_sub]
    branch_eq
  · simp only [sdeLB2, ovMax2]
    rw [bsub_one_sub]
    simp only [gabLB2, ovDef2, ovTerm2, pK2, pY2, Fintype.sum_bool, Bool.not_false, bmax_sub]
    branch_eq

/-- **The printed upper bounds are the min-overlap upper bounds.** -/
theorem gabUB2_eq (hp : IsObs2 p) (a : Bool) : gabUB2 p a = sdeUB2 p a := by
  have h0 := total_expand2 hp 𝟘
  have h1 := total_expand2 hp 𝟙
  cases a
  · simp only [sdeUB2, ovMax2]
    rw [bsub_sub]
    simp only [gabUB2, ovDef2, ovTerm2, pK2, pY2, Fintype.sum_bool, Bool.not_true, bsub_max]
    branch_eq
  · simp only [gabUB2, sdeUB2, ovMin2, ovDef2, ovTerm2, pK2, pY2, Fintype.sum_bool,
      Bool.not_false, bsub_max]
    branch_eq

/-! ## The theorems with the printed displays -/

section Printed

variable (hp : IsObs2 p) (a : Bool) {lam : ℝ}
include hp

/-- **Theorem 3 at `a = a' = a''`, lower bound, printed form**
(`eq:bounds_SDE_II_1`, `eq:bounds_SDE_II_0`). -/
theorem thm3_diag_isLeast_gab : IsLeast {t | ∃ q ∈ Fjoint2 p, nde2 a a a q = t} (gabLB2 p a) := by
  rw [gabLB2_eq hp]; exact thm3_diag_isLeast hp a

/-- **Theorem 3 at `a = a' = a''`, upper bound, printed form.** -/
theorem thm3_diag_isGreatest_gab :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nde2 a a a q = t} (gabUB2 p a) := by
  rw [gabUB2_eq hp]; exact thm3_diag_isGreatest hp a

/-- **Theorem 3 at `a = a' = a''` under total randomization, lower bound,
printed form.** -/
theorem thm3_diag_tot_isLeast_gab (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Ftot2 p, nde2 a a a (mix2 lam qq) = t} (gabLB2 p a) := by
  rw [gabLB2_eq hp]; exact thm3_diag_tot_isLeast hp a hlam

/-- **Theorem 3 at `a = a' = a''` under total randomization, upper bound,
printed form.** -/
theorem thm3_diag_tot_isGreatest_gab (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Ftot2 p, nde2 a a a (mix2 lam qq) = t} (gabUB2 p a) := by
  rw [gabUB2_eq hp]; exact thm3_diag_tot_isGreatest hp a hlam

/-- **Theorem 3 at `a = a' = a''` under partial-joint randomization, lower
bound, printed form.** -/
theorem thm3_diag_sw_isLeast_gab (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Fsw2 p, nde2 a a a (mix2 lam qq) = t} (gabLB2 p a) := by
  rw [gabLB2_eq hp]; exact thm3_diag_sw_isLeast hp a hlam

/-- **Theorem 3 at `a = a' = a''` under partial-joint randomization, upper
bound, printed form.** -/
theorem thm3_diag_sw_isGreatest_gab (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Fsw2 p, nde2 a a a (mix2 lam qq) = t} (gabUB2 p a) := by
  rw [gabUB2_eq hp]; exact thm3_diag_sw_isGreatest hp a hlam

/-- **Result 5 at `a_m = a_l`, lower bound, printed form.** -/
theorem res5_isLeast_gab : IsLeast {t | ∃ Q ∈ FjointX2 p, sde2 a a Q = t} (gabLB2 p a) := by
  rw [gabLB2_eq hp]; exact res5_isLeast hp a

/-- **Result 5 at `a_m = a_l`, upper bound, printed form.** -/
theorem res5_isGreatest_gab :
    IsGreatest {t | ∃ Q ∈ FjointX2 p, sde2 a a Q = t} (gabUB2 p a) := by
  rw [gabUB2_eq hp]; exact res5_isGreatest hp a

/-- **Theorem 4 under fully-joint randomization, lower bound, printed form.** -/
theorem thm4_joint_isLeast_gab :
    IsLeast {t | ∃ Q ∈ FpopX2 p, sde2 a a Q = t} (gabLB2 p a) := by
  rw [gabLB2_eq hp]; exact thm4_joint_isLeast hp a

/-- **Theorem 4 under fully-joint randomization, upper bound, printed form.** -/
theorem thm4_joint_isGreatest_gab :
    IsGreatest {t | ∃ Q ∈ FpopX2 p, sde2 a a Q = t} (gabUB2 p a) := by
  rw [gabUB2_eq hp]; exact thm4_joint_isGreatest hp a

/-- **Theorem 4 under total randomization, lower bound, printed form.** -/
theorem thm4_tot_isLeast_gab (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FtotPopX2 p lam, sde2 a a (mixX2 lam QQ) = t} (gabLB2 p a) := by
  rw [gabLB2_eq hp]; exact thm4_tot_isLeast hp a hlam

/-- **Theorem 4 under total randomization, upper bound, printed form.** -/
theorem thm4_tot_isGreatest_gab (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FtotPopX2 p lam, sde2 a a (mixX2 lam QQ) = t} (gabUB2 p a) := by
  rw [gabUB2_eq hp]; exact thm4_tot_isGreatest hp a hlam

/-- **Theorem 4 under partial-joint randomization, lower bound, printed form.** -/
theorem thm4_sw_isLeast_gab (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FswPopX2 p lam, sde2 a a (mixX2 lam QQ) = t} (gabLB2 p a) := by
  rw [gabLB2_eq hp]; exact thm4_sw_isLeast hp a hlam

/-- **Theorem 4 under partial-joint randomization, upper bound, printed form.** -/
theorem thm4_sw_isGreatest_gab (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FswPopX2 p lam, sde2 a a (mixX2 lam QQ) = t} (gabUB2 p a) := by
  rw [gabUB2_eq hp]; exact thm4_sw_isGreatest hp a hlam

end Printed

end Setting2
end SeparableBounds
