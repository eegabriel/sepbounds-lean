import SeparableBounds.Theorem2
import SeparableBounds.Randomization
import SeparableBounds.Bridge

/-!
# Indirect effects in Setting I

Section S1 of the Supplementary Materials defines the natural indirect effect
`NIE(a) = Pr{Y(a, M(1)) = 1} - Pr{Y(a, M(0)) = 1}` and the separable indirect
effect `SIE(a_y) = Pr{Y(A^M = 1, A^Y = a_y) = 1} - Pr{Y(A^M = 0, A^Y = a_y) = 1}`.
Each is an identified probability minus or plus the cross-world probability of
Theorem 1:

* `NIE(1) = Pr(Y = 1 ∣ A = 1) - Pr{Y(1, M(0)) = 1}`,
* `NIE(0) = Pr{Y(0, M(1)) = 1} - Pr(Y = 1 ∣ A = 0)`,

and likewise for `SIE` with the cross-world term `xcw`.  The sharp bounds on the
cross-world probability (`cw_isLeast`, `cw_isGreatest`, and `xcw_mem` at the
population level) therefore give sharp bounds on both indirect effects, at every
tier where the direct effects have them.  The printed displays
`eq:bounds_NIEI_1` and `eq:bounds_NIEI_0` are proved equal to these bounds
(`nieLBprint_eq`, `nieUBprint_eq`).

Finally `nde_add_nie` and `sde_add_sie` record the decompositions of the total
effect, `NDE(1) + NIE(0) = NDE(0) + NIE(1) = TE`, and their separable analogues.
-/

namespace SeparableBounds

open Finset

variable {p : Bool → Bool → Bool → ℝ}

/-! ## Definitions -/

/-- The natural indirect effect `NIE(a) = Pr{Y(a, M(1)) = 1} - Pr{Y(a, M(0)) = 1}`. -/
def nie (a : Bool) (q : RT → ℝ) : ℝ := cw a 𝟙 q - cw a 𝟘 q

/-- The separable indirect effect
`SIE(a_y) = Pr{Y(A^M = 1, A^Y = a_y) = 1} - Pr{Y(A^M = 0, A^Y = a_y) = 1}`. -/
def sie (aY : Bool) (Q : XRT → ℝ) : ℝ := xcw aY 𝟙 Q - xcw aY 𝟘 Q

/-- The sharp lower bound on `NIE(a)` and `SIE(a)`, in cross-world form. -/
def nieLB (p : Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => cwMin p 𝟘 - pY p 𝟘
  | 𝟙 => pY p 𝟙 - cwMax p 𝟙

/-- The sharp upper bound on `NIE(a)` and `SIE(a)`, in cross-world form. -/
def nieUB (p : Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => cwMax p 𝟘 - pY p 𝟘
  | 𝟙 => pY p 𝟙 - cwMin p 𝟙

/-! ## The indirect effects in terms of the cross-world probability -/

lemma nie_zero {q : RT → ℝ} (hq : q ∈ Fjoint p) : nie 𝟘 q = cw 𝟘 (!𝟘) q - pY p 𝟘 := by
  rw [nie, cw_self hq 𝟘]; rfl

lemma nie_one {q : RT → ℝ} (hq : q ∈ Fjoint p) : nie 𝟙 q = pY p 𝟙 - cw 𝟙 (!𝟙) q := by
  rw [nie, cw_self hq 𝟙]; rfl

lemma sie_zero {Q : XRT → ℝ} (hQ : Q ∈ FobsX p) : sie 𝟘 Q = xcw 𝟘 (!𝟘) Q - pY p 𝟘 := by
  rw [sie, xcw_diag hQ 𝟘]; rfl

lemma sie_one {Q : XRT → ℝ} (hQ : Q ∈ FobsX p) : sie 𝟙 Q = pY p 𝟙 - xcw 𝟙 (!𝟙) Q := by
  rw [sie, xcw_diag hQ 𝟙]; rfl

/-- `xcw` at the pull-back of a natural-effect law is `cw`. -/
lemma xcw_pull (q : RT → ℝ) (aY aM : Bool) : xcw aY aM (pull q) = cw aY aM q := by
  rw [xcw, prob_eq_sum_filter,
    show (∑ R ∈ univ.filter fun R : XRT => R.Y aY aM (R.M aM aY) = 𝟙, pull q R)
      = ∑ R ∈ univ.filter fun R : XRT => R.Y aY aM (R.M aM aY) = 𝟙,
          ∑ r, if sec r = R then q r else 0 from rfl,
    sum_push_mem_gen]
  simp only [mem_filter, mem_univ, true_and, cw, cwCoeff, ite_mul, one_mul, zero_mul]
  rfl

/-! ## The cross-world probability at the population level -/

/-- Sharp lower bound on `Pr{Y(A^M = 1 - a, A^Y = a) = 1}` under `sep1`. -/
theorem xcw_pop_isLeast (hp : IsObs p) (a : Bool) :
    IsLeast {t | ∃ Q ∈ FpopX p, xcw a (!a) Q = t} (cwMin p a) := by
  obtain ⟨⟨q, hq, hv⟩, _⟩ := cw_isLeast hp a
  exact isLeast_of_attain ⟨pull q, FjointX_subset_FpopX (pull_mem hq), by rw [xcw_pull, hv]⟩
    fun Q hQ => (xcw_mem hp hQ a).1

theorem xcw_pop_isGreatest (hp : IsObs p) (a : Bool) :
    IsGreatest {t | ∃ Q ∈ FpopX p, xcw a (!a) Q = t} (cwMax p a) := by
  obtain ⟨⟨q, hq, hv⟩, _⟩ := cw_isGreatest hp a
  exact isGreatest_of_attain ⟨pull q, FjointX_subset_FpopX (pull_mem hq), by rw [xcw_pull, hv]⟩
    fun Q hQ => (xcw_mem hp hQ a).2

/-- The same under the individual-level exclusions. -/
theorem xcw_joint_isLeast (hp : IsObs p) (a : Bool) :
    IsLeast {t | ∃ Q ∈ FjointX p, xcw a (!a) Q = t} (cwMin p a) := by
  obtain ⟨⟨q, hq, hv⟩, _⟩ := cw_isLeast hp a
  exact isLeast_of_attain ⟨pull q, pull_mem hq, by rw [xcw_pull, hv]⟩
    fun Q hQ => (xcw_mem hp (FjointX_subset_FpopX hQ) a).1

theorem xcw_joint_isGreatest (hp : IsObs p) (a : Bool) :
    IsGreatest {t | ∃ Q ∈ FjointX p, xcw a (!a) Q = t} (cwMax p a) := by
  obtain ⟨⟨q, hq, hv⟩, _⟩ := cw_isGreatest hp a
  exact isGreatest_of_attain ⟨pull q, pull_mem hq, by rw [xcw_pull, hv]⟩
    fun Q hQ => (xcw_mem hp (FjointX_subset_FpopX hQ) a).2

/-! ## Sharp bounds on `NIE(a)` -/

section Theorems

variable (hp : IsObs p) (a : Bool) {lam : ℝ}
include hp

/-- **Sharp lower bound on `NIE(a)`** under fully-joint randomization and
consistency. -/
theorem nie_isLeast : IsLeast {t | ∃ q ∈ Fjoint p, nie a q = t} (nieLB p a) := by
  cases a
  · exact isLeast_shift (g := cw 𝟘 (!𝟘)) (fun q hq => nie_zero hq) (cw_isLeast hp 𝟘)
  · exact isLeast_flip (g := cw 𝟙 (!𝟙)) (fun q hq => nie_one hq) (cw_isGreatest hp 𝟙)

/-- **Sharp upper bound on `NIE(a)`.** -/
theorem nie_isGreatest : IsGreatest {t | ∃ q ∈ Fjoint p, nie a q = t} (nieUB p a) := by
  cases a
  · exact isGreatest_shift (g := cw 𝟘 (!𝟘)) (fun q hq => nie_zero hq) (cw_isGreatest hp 𝟘)
  · exact isGreatest_flip (g := cw 𝟙 (!𝟙)) (fun q hq => nie_one hq) (cw_isLeast hp 𝟙)

theorem nie_tot_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Ftot p, nie a (mix lam qq) = t} (nieLB p a) := by
  rw [tot_values_eq (nie a) hlam]; exact nie_isLeast hp a

theorem nie_tot_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Ftot p, nie a (mix lam qq) = t} (nieUB p a) := by
  rw [tot_values_eq (nie a) hlam]; exact nie_isGreatest hp a

theorem nie_sw_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Fsw p, nie a (mix lam qq) = t} (nieLB p a) := by
  rw [sw_values_eq (nie a) hlam]; exact nie_isLeast hp a

theorem nie_sw_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Fsw p, nie a (mix lam qq) = t} (nieUB p a) := by
  rw [sw_values_eq (nie a) hlam]; exact nie_isGreatest hp a

/-! ## Sharp bounds on `SIE(a)` -/

/-- **`SIE(a)` under the individual-level exclusions, lower bound** (the
indirect-effect half of Result 2). -/
theorem sie_joint_isLeast : IsLeast {t | ∃ Q ∈ FjointX p, sie a Q = t} (nieLB p a) := by
  cases a
  · exact isLeast_shift (g := xcw 𝟘 (!𝟘))
      (fun Q hQ => sie_zero (FjointX_subset_FpopX hQ).1) (xcw_joint_isLeast hp 𝟘)
  · exact isLeast_flip (g := xcw 𝟙 (!𝟙))
      (fun Q hQ => sie_one (FjointX_subset_FpopX hQ).1) (xcw_joint_isGreatest hp 𝟙)

theorem sie_joint_isGreatest : IsGreatest {t | ∃ Q ∈ FjointX p, sie a Q = t} (nieUB p a) := by
  cases a
  · exact isGreatest_shift (g := xcw 𝟘 (!𝟘))
      (fun Q hQ => sie_zero (FjointX_subset_FpopX hQ).1) (xcw_joint_isGreatest hp 𝟘)
  · exact isGreatest_flip (g := xcw 𝟙 (!𝟙))
      (fun Q hQ => sie_one (FjointX_subset_FpopX hQ).1) (xcw_joint_isLeast hp 𝟙)

theorem sie_sw_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FswX p, sie a (mixX lam QQ) = t} (nieLB p a) := by
  rw [swX_values_eq (sie a) hlam]; exact sie_joint_isLeast hp a

theorem sie_sw_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FswX p, sie a (mixX lam QQ) = t} (nieUB p a) := by
  rw [swX_values_eq (sie a) hlam]; exact sie_joint_isGreatest hp a

/-- **`SIE(a)` under the population-level exclusion `sep1`, lower bound** (the
indirect-effect half of Theorem 2, single-law program). -/
theorem sie_pop_isLeast : IsLeast {t | ∃ Q ∈ FpopX p, sie a Q = t} (nieLB p a) := by
  cases a
  · exact isLeast_shift (g := xcw 𝟘 (!𝟘)) (fun Q hQ => sie_zero hQ.1) (xcw_pop_isLeast hp 𝟘)
  · exact isLeast_flip (g := xcw 𝟙 (!𝟙)) (fun Q hQ => sie_one hQ.1) (xcw_pop_isGreatest hp 𝟙)

theorem sie_pop_isGreatest : IsGreatest {t | ∃ Q ∈ FpopX p, sie a Q = t} (nieUB p a) := by
  cases a
  · exact isGreatest_shift (g := xcw 𝟘 (!𝟘)) (fun Q hQ => sie_zero hQ.1)
      (xcw_pop_isGreatest hp 𝟘)
  · exact isGreatest_flip (g := xcw 𝟙 (!𝟙)) (fun Q hQ => sie_one hQ.1) (xcw_pop_isLeast hp 𝟙)

/-- **Theorem 2's indirect-effect counterpart under total randomization.** -/
theorem sie_totPop_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FtotPopX p lam, sie a (mixX lam QQ) = t} (nieLB p a) := by
  rw [totPopX_values_eq (sie a) hlam]; exact sie_pop_isLeast hp a

theorem sie_totPop_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FtotPopX p lam, sie a (mixX lam QQ) = t} (nieUB p a) := by
  rw [totPopX_values_eq (sie a) hlam]; exact sie_pop_isGreatest hp a

/-- **Theorem 2's indirect-effect counterpart under partial-joint randomization.** -/
theorem sie_swPop_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FswPopX p lam, sie a (mixX lam QQ) = t} (nieLB p a) := by
  rw [swPopX_values_eq (sie a) hlam]; exact sie_pop_isLeast hp a

theorem sie_swPop_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FswPopX p lam, sie a (mixX lam QQ) = t} (nieUB p a) := by
  rw [swPopX_values_eq (sie a) hlam]; exact sie_pop_isGreatest hp a

end Theorems

/-! ## Decomposition of the total effect -/

/-- `NDE(1) + NIE(0) = Pr(Y = 1 ∣ A = 1) - Pr(Y = 1 ∣ A = 0)`. -/
lemma nde_add_nie {q : RT → ℝ} (hq : q ∈ Fjoint p) : nde 𝟙 q + nie 𝟘 q = pY p 𝟙 - pY p 𝟘 := by
  rw [nde_eq_cw_sub, nie, cw_self hq 𝟙, cw_self hq 𝟘]; ring

/-- `NDE(0) + NIE(1) = Pr(Y = 1 ∣ A = 1) - Pr(Y = 1 ∣ A = 0)`. -/
lemma nde_add_nie' {q : RT → ℝ} (hq : q ∈ Fjoint p) : nde 𝟘 q + nie 𝟙 q = pY p 𝟙 - pY p 𝟘 := by
  rw [nde_eq_cw_sub, nie, cw_self hq 𝟙, cw_self hq 𝟘]; ring

/-- `SDE(1) + SIE(0) = Pr(Y = 1 ∣ A = 1) - Pr(Y = 1 ∣ A = 0)`. -/
lemma sde_add_sie {Q : XRT → ℝ} (hQ : Q ∈ FobsX p) : sde 𝟙 Q + sie 𝟘 Q = pY p 𝟙 - pY p 𝟘 := by
  rw [sde_eq_xcw, sie, xcw_diag hQ 𝟙, xcw_diag hQ 𝟘]; ring

/-- `SDE(0) + SIE(1) = Pr(Y = 1 ∣ A = 1) - Pr(Y = 1 ∣ A = 0)`. -/
lemma sde_add_sie' {Q : XRT → ℝ} (hQ : Q ∈ FobsX p) : sde 𝟘 Q + sie 𝟙 Q = pY p 𝟙 - pY p 𝟘 := by
  rw [sde_eq_xcw, sie, xcw_diag hQ 𝟙, xcw_diag hQ 𝟘]; ring

/-! ## The printed displays -/

/-- The printed lower bounds `eq:bounds_NIEI_0` (`a = 0`) and `eq:bounds_NIEI_1`
(`a = 1`), with `p_{ym·a} = p a m y`. -/
def nieLBprint (p : Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 =>
    max (max (-p 𝟙 𝟘 𝟘 - p 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙)
      (-2 + p 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙))
      (-1 + p 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘)
  | 𝟙 =>
    max (max (-p 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘)
      (-p 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 - p 𝟘 𝟘 𝟙))
      (-1 + p 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 + p 𝟘 𝟘 𝟙)

/-- The printed upper bounds `eq:bounds_NIEI_0` and `eq:bounds_NIEI_1`. -/
def nieUBprint (p : Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 =>
    min (min (1 - p 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙)
      (p 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘))
      (p 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟙)
  | 𝟙 =>
    min (min (2 - p 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 - p 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙)
      (1 - p 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘))
      (p 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙)

theorem nieLBprint_eq (hp : IsObs p) (a : Bool) : nieLBprint p a = nieLB p a := by
  have h0 := total_expand hp 𝟘
  have h1 := total_expand hp 𝟙
  cases a
  · simp only [nieLBprint, nieLB, cwMin, pM, pY, Fintype.sum_bool, Bool.not_false, bmax_sub]
    branch_eq
  · simp only [nieLB, cwMax]
    rw [bsub_one_sub]
    simp only [nieLBprint, pM, pY, Fintype.sum_bool, Bool.not_true, bmax_sub]
    branch_eq

theorem nieUBprint_eq (hp : IsObs p) (a : Bool) : nieUBprint p a = nieUB p a := by
  have h0 := total_expand hp 𝟘
  have h1 := total_expand hp 𝟙
  cases a
  · simp only [nieUB, cwMax]
    rw [bsub_sub]
    simp only [nieUBprint, pM, pY, Fintype.sum_bool, Bool.not_false, bsub_max]
    branch_eq
  · simp only [nieUBprint, nieUB, cwMin, pM, pY, Fintype.sum_bool, Bool.not_true, bsub_max]
    branch_eq

end SeparableBounds
