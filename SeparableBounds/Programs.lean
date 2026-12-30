import SeparableBounds.ResponseTypes

/-!
# The linear programs, and the validity half of the bounds

`Fjoint p` is the feasible set of the linear program of Section S3 (`app:linprog`) of the
Supplementary Materials: the response-type distributions `q` compatible with the
observed law `p` under **joint randomization** (`Pr(R = r ∣ A = a) = q r` for both
arms) and consistency.

This file records the elementary consequences of feasibility and then the
*validity* half of the sharp bounds: six linear inequalities on the cross-world
probability `Pr{Y(a, M(a')) = 1}`, each certified by a pointwise inequality
between coefficient vectors.  Summing a pointwise inequality against `q ≥ 0`
turns it into an inequality between linear functionals; this is exactly the
weak-duality certificate argument.
-/

namespace SeparableBounds

open Finset

/-- The feasible set of the joint-randomization program: response-type
distributions compatible with the observed law `p`. -/
def Fjoint (p : Bool → Bool → Bool → ℝ) : Set (RT → ℝ) :=
  {q | (∀ r, 0 ≤ q r) ∧ (∑ r, q r = 1) ∧ ∀ a m y, obs q a m y = p a m y}

variable {p : Bool → Bool → Bool → ℝ} {q : RT → ℝ}

lemma Fj_nonneg (hq : q ∈ Fjoint p) (r : RT) : 0 ≤ q r := hq.1 r

lemma Fj_sum_one (hq : q ∈ Fjoint p) : ∑ r, q r = 1 := hq.2.1

lemma Fj_obs (hq : q ∈ Fjoint p) (a m y : Bool) : obs q a m y = p a m y := hq.2.2 a m y

/-! ### Boolean summation helpers -/

private lemma sum_bool_ite_and (P : Prop) [Decidable P] (b : Bool) :
    ∑ y : Bool, (if P ∧ b = y then (1 : ℝ) else 0) = if P then 1 else 0 := by
  by_cases hP : P
  · cases b <;> simp [hP]
  · simp [hP]

private lemma sum_bool_ite_fst (b : Bool) (g : Bool → Bool) :
    ∑ m : Bool, (if b = m ∧ g m = 𝟙 then (1 : ℝ) else 0) = if g b = 𝟙 then 1 else 0 := by
  cases b <;> (rw [Fintype.sum_bool]; simp)

/-! ### Identified functionals -/

/-- Under feasibility, `Pr(M = m ∣ A = a)` is the `q`-mass of `{r : M(a) = m}`. -/
lemma pM_eq_sum (hq : q ∈ Fjoint p) (a m : Bool) :
    pM p a m = ∑ r, (if r.M a = m then (1 : ℝ) else 0) * q r := by
  have h : pM p a m = ∑ y, obs q a m y := by
    simp [pM, Fj_obs hq]
  rw [h]
  simp only [obs_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, sum_bool_ite_and]

/-- Under feasibility, `Pr{Y(a, M(a)) = 1} = Pr(Y = 1 ∣ A = a)`: the same-world
contrast is identified by consistency.  This is what makes one of the two terms
of `NDE(a*)` identified when `a = a*`. -/
lemma cw_self (hq : q ∈ Fjoint p) (a : Bool) : cw a a q = pY p a := by
  have h : pY p a = ∑ m, obs q a m 𝟙 := by simp [pY, Fj_obs hq]
  rw [h]
  simp only [obs_eq_sum_ite, cw, cwCoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, sum_bool_ite_fst]

/-! ### Pointwise certificates

Each of the six inequalities below is an inequality between integer coefficient
vectors on the 64 response types, verified by case analysis on the relevant
Boolean coordinates. -/

/-- `cwCoeff` written in terms of the four Boolean coordinates that the
certificates below involve. -/
private lemma cwCoeff_split (a a' : Bool) (r : RT) :
    cwCoeff a a' r = if (if r.M a' = 𝟘 then r.Y a 𝟘 else r.Y a 𝟙) = 𝟙 then (1 : ℝ) else 0 := by
  unfold cwCoeff; cases h : r.M a' <;> simp_all

lemma cert_lo_one (a a' : Bool) (r : RT) :
    (if r.M a = 𝟙 ∧ r.Y a 𝟙 = 𝟙 then (1 : ℝ) else 0) - (if r.M a' = 𝟘 then (1 : ℝ) else 0)
      ≤ cwCoeff a a' r := by
  rw [cwCoeff_split]
  cases hM : r.M a <;> cases hM' : r.M a' <;> cases h1 : r.Y a 𝟙 <;> cases h0 : r.Y a 𝟘 <;>
    norm_num

lemma cert_lo_zero (a a' : Bool) (r : RT) :
    (if r.M a = 𝟘 ∧ r.Y a 𝟘 = 𝟙 then (1 : ℝ) else 0) - (if r.M a' = 𝟙 then (1 : ℝ) else 0)
      ≤ cwCoeff a a' r := by
  rw [cwCoeff_split]
  cases hM : r.M a <;> cases hM' : r.M a' <;> cases h1 : r.Y a 𝟙 <;> cases h0 : r.Y a 𝟘 <;>
    norm_num

lemma cert_hi_one (a a' : Bool) (r : RT) :
    cwCoeff a a' r ≤
      1 - (if r.M a = 𝟙 ∧ r.Y a 𝟙 = 𝟘 then (1 : ℝ) else 0) + (if r.M a' = 𝟘 then (1 : ℝ) else 0) := by
  rw [cwCoeff_split]
  cases hM : r.M a <;> cases hM' : r.M a' <;> cases h1 : r.Y a 𝟙 <;> cases h0 : r.Y a 𝟘 <;>
    norm_num

lemma cert_hi_zero (a a' : Bool) (r : RT) :
    cwCoeff a a' r ≤
      1 - (if r.M a = 𝟘 ∧ r.Y a 𝟘 = 𝟘 then (1 : ℝ) else 0) + (if r.M a' = 𝟙 then (1 : ℝ) else 0) := by
  rw [cwCoeff_split]
  cases hM : r.M a <;> cases hM' : r.M a' <;> cases h1 : r.Y a 𝟙 <;> cases h0 : r.Y a 𝟘 <;>
    norm_num

/-! ### Validity of the cross-world bounds -/

lemma cw_nonneg (hq : q ∈ Fjoint p) (a a' : Bool) : 0 ≤ cw a a' q :=
  sum_nonneg fun r _ => mul_nonneg (cwCoeff_nonneg a a' r) (Fj_nonneg hq r)

lemma cw_le_one (hq : q ∈ Fjoint p) (a a' : Bool) : cw a a' q ≤ 1 := by
  calc cw a a' q ≤ ∑ r, 1 * q r :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (cwCoeff_le_one a a' r) (Fj_nonneg hq r)
    _ = 1 := by simpa using Fj_sum_one hq

lemma cw_ge_lo_one (hq : q ∈ Fjoint p) (a a' : Bool) :
    p a 𝟙 𝟙 - pM p a' 𝟘 ≤ cw a a' q := by
  have h1 : p a 𝟙 𝟙 = ∑ r, (if r.M a = 𝟙 ∧ r.Y a 𝟙 = 𝟙 then (1 : ℝ) else 0) * q r := by
    rw [← Fj_obs hq a 𝟙 𝟙, obs_eq_sum_ite]
  rw [h1, pM_eq_sum hq, ← Finset.sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (cert_lo_one a a' r) (Fj_nonneg hq r)

lemma cw_ge_lo_zero (hq : q ∈ Fjoint p) (a a' : Bool) :
    p a 𝟘 𝟙 - pM p a' 𝟙 ≤ cw a a' q := by
  have h1 : p a 𝟘 𝟙 = ∑ r, (if r.M a = 𝟘 ∧ r.Y a 𝟘 = 𝟙 then (1 : ℝ) else 0) * q r := by
    rw [← Fj_obs hq a 𝟘 𝟙, obs_eq_sum_ite]
  rw [h1, pM_eq_sum hq, ← Finset.sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (cert_lo_zero a a' r) (Fj_nonneg hq r)

lemma cw_le_hi_one (hq : q ∈ Fjoint p) (a a' : Bool) :
    cw a a' q ≤ 1 - p a 𝟙 𝟘 + pM p a' 𝟘 := by
  have h1 : p a 𝟙 𝟘 = ∑ r, (if r.M a = 𝟙 ∧ r.Y a 𝟙 = 𝟘 then (1 : ℝ) else 0) * q r := by
    rw [← Fj_obs hq a 𝟙 𝟘, obs_eq_sum_ite]
  have key : 1 - p a 𝟙 𝟘 + pM p a' 𝟘
      = ∑ r, ((1 : ℝ) - (if r.M a = 𝟙 ∧ r.Y a 𝟙 = 𝟘 then (1 : ℝ) else 0)
                + (if r.M a' = 𝟘 then (1 : ℝ) else 0)) * q r := by
    simp only [sub_mul, add_mul, one_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Fj_sum_one hq, h1, pM_eq_sum hq]
  rw [key]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (cert_hi_one a a' r) (Fj_nonneg hq r)

lemma cw_le_hi_zero (hq : q ∈ Fjoint p) (a a' : Bool) :
    cw a a' q ≤ 1 - p a 𝟘 𝟘 + pM p a' 𝟙 := by
  have h1 : p a 𝟘 𝟘 = ∑ r, (if r.M a = 𝟘 ∧ r.Y a 𝟘 = 𝟘 then (1 : ℝ) else 0) * q r := by
    rw [← Fj_obs hq a 𝟘 𝟘, obs_eq_sum_ite]
  have key : 1 - p a 𝟘 𝟘 + pM p a' 𝟙
      = ∑ r, ((1 : ℝ) - (if r.M a = 𝟘 ∧ r.Y a 𝟘 = 𝟘 then (1 : ℝ) else 0)
                + (if r.M a' = 𝟙 then (1 : ℝ) else 0)) * q r := by
    simp only [sub_mul, add_mul, one_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Fj_sum_one hq, h1, pM_eq_sum hq]
  rw [key]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (cert_hi_zero a a' r) (Fj_nonneg hq r)

end SeparableBounds
