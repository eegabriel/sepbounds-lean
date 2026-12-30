/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import SeparableBounds.Basic

/-!
# Response types, observed data, and the estimands of Setting I

This file sets up the finite parameterization of Setting I of

> *Partial identification of natural and separable effects in binary causal
> mediation* (Sections 2.3 (`sec:settings`) and 3.1 of the main text; Sections S3
> and S5–S6 of the Supplementary Materials),

the setting with a single binary mediator `M`, binary outcome `Y`, binary
exposure `A`, and arbitrary unmeasured `M`–`Y` confounding `U`.

Following Section S3 (`app:linprog`) of the Supplementary Materials, a subject's *response type*
`r = (R_M, R_Y)` records

* `R_M : {0,1} → {0,1}`, the value `M` would take under each value of `A`, and
* `R_Y : {0,1}² → {0,1}`, the value `Y` would take under each value of `(A, M)`.

There are `2^2 * 2^4 = 64` response types.  All counterfactual contrasts of
interest are linear functionals of the population distribution `q` of `r`
(Proposition 3 and Corollary 1 of Sachs et al. 2023), and the observed-data
constraints are linear in `q`; this is the linear program of Section S3.

Booleans stand for `{0,1}` throughout, with `true` playing the role of `1`.
-/

namespace SeparableBounds

open Finset

/-! ## Response types -/

/-- A response type for Setting I: the pair of functions `(R_M, R_Y)` recording
the mediator `M(a)` under each exposure level and the outcome `Y(a, m)` under
each exposure/mediator combination.  There are 64 of them. -/
structure RT where
  /-- `M a` is the counterfactual `M(a)`. -/
  M : Bool → Bool
  /-- `Y a m` is the counterfactual `Y(a, m)`. -/
  Y : Bool → Bool → Bool
  deriving DecidableEq

/-- The equivalence used to transport finiteness onto `RT`. -/
def rtEquiv : RT ≃ ((Bool → Bool) × (Bool → Bool → Bool)) where
  toFun r := (r.M, r.Y)
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype RT := Fintype.ofEquiv _ rtEquiv.symm

@[simp] lemma card_RT : Fintype.card RT = 64 := by
  rw [Fintype.card_congr rtEquiv]; simp

/-! ## Observed data

Under consistency, a subject assigned `A = a` is observed with
`M = R_M(a)` and `Y = R_Y(a, R_M(a))`.  Hence `Pr(M = m, Y = y ∣ A = a)` is the
total `q`-mass of the response types in `obsCell a m y`; this is equation
(S15) (`eq:obsconstraint`) of the Supplementary Materials. -/

/-- The observed-data cell: those response types that, in arm `a`, produce
`M = m` and `Y = y`. -/
def obsCell (a m y : Bool) : Finset RT :=
  univ.filter fun r => r.M a = m ∧ r.Y a m = y

/-- `obs q a m y` is the model-implied `Pr(M = m, Y = y ∣ A = a)` under the
response-type distribution `q`. -/
def obs (q : RT → ℝ) (a m y : Bool) : ℝ := ∑ r ∈ obsCell a m y, q r

lemma obs_eq_sum_ite (q : RT → ℝ) (a m y : Bool) :
    obs q a m y = ∑ r, (if r.M a = m ∧ r.Y a m = y then (1 : ℝ) else 0) * q r := by
  simp [obs, obsCell, sum_filter, ite_mul]

/-- An observed-data distribution for Setting I: nonnegative, and summing to one
within each arm.  No further restriction is imposed, since in Setting I the
observed law is unconstrained by the model. -/
structure IsObs (p : Bool → Bool → Bool → ℝ) : Prop where
  nonneg : ∀ a m y, 0 ≤ p a m y
  total : ∀ a, ∑ m, ∑ y, p a m y = 1

/-- `pM p a m = Pr(M = m ∣ A = a)`. -/
def pM (p : Bool → Bool → Bool → ℝ) (a m : Bool) : ℝ := ∑ y, p a m y

/-- `pY p a = Pr(Y = 1 ∣ A = a)`. -/
def pY (p : Bool → Bool → Bool → ℝ) (a : Bool) : ℝ := ∑ m, p a m 𝟙

lemma pM_nonneg {p : Bool → Bool → Bool → ℝ} (hp : IsObs p) (a m : Bool) : 0 ≤ pM p a m :=
  sum_nonneg fun y _ => hp.nonneg a m y

lemma pM_add_pM {p : Bool → Bool → Bool → ℝ} (hp : IsObs p) (a : Bool) :
    pM p a 𝟘 + pM p a 𝟙 = 1 := by
  have := hp.total a
  simp [pM] at this ⊢
  linarith

/-! ## The estimands

`cw a a' q` is the cross-world probability `Pr{Y(a, M(a')) = 1}`; the natural
direct effect of the main text, equation (26) (`eq:NDE`), is
`NDE(a') = Pr{Y(1, M(a')) = 1} - Pr{Y(0, M(a')) = 1}`. -/

/-- The coefficient of `Pr{Y(a, M(a')) = 1}` on the response type `r`. -/
def cwCoeff (a a' : Bool) (r : RT) : ℝ := if r.Y a (r.M a') = 𝟙 then 1 else 0

/-- `cw a a' q = Pr{Y(a, M(a')) = 1}`, a linear functional of `q`. -/
def cw (a a' : Bool) (q : RT → ℝ) : ℝ := ∑ r, cwCoeff a a' r * q r

/-- The coefficient of `NDE(a*)` on the response type `r`; this is the vector
`g` of equation (S32) (`eq:objfactor`) of the Supplementary Materials. -/
def ndeCoeff (astar : Bool) (r : RT) : ℝ := cwCoeff 𝟙 astar r - cwCoeff 𝟘 astar r

/-- The natural direct effect `NDE(a*)` as a linear functional of `q`. -/
def nde (astar : Bool) (q : RT → ℝ) : ℝ := ∑ r, ndeCoeff astar r * q r

lemma nde_eq_cw_sub (astar : Bool) (q : RT → ℝ) :
    nde astar q = cw 𝟙 astar q - cw 𝟘 astar q := by
  simp [nde, cw, ndeCoeff, sub_mul, sum_sub_distrib]

lemma cwCoeff_nonneg (a a' : Bool) (r : RT) : 0 ≤ cwCoeff a a' r := by
  unfold cwCoeff; split <;> norm_num

lemma cwCoeff_le_one (a a' : Bool) (r : RT) : cwCoeff a a' r ≤ 1 := by
  unfold cwCoeff; split <;> norm_num

end SeparableBounds
