import SeparableBounds.Setting2.Gabriel

/-!
# Indirect effects in Setting II

Section S1 of the Supplementary Materials defines, with `K = (L, M)`,

* `NIE(a_y) = Pr{Y(a_y, L(1), M(1, L(1))) = 1} - Pr{Y(a_y, L(0), M(0, L(0))) = 1}`,
* `SIE(a_y) = Pr{Y(A^L = 1, A^M = 1, A^Y = a_y) = 1} - Pr{Y(A^L = 0, A^M = 0, A^Y = a_y) = 1}`.

As in Setting I, each is an identified probability minus or plus a cross-world
probability, `Pr{Y(b, K(1 - b)) = 1}`, whose sharp limits are the min-overlap
limits `ovMin2 p b` and `ovMax2 p b`.  This file proves that those limits are
attained (`cw2_isLeast`, `cw2_isGreatest`), transfers them to sharp bounds on
`NIE` and `SIE` at every tier where the direct effects have them, and proves the
printed displays `eq:bounds_SIE_II_1` and `eq:bounds_SIE_II_0` equal to these
bounds.
-/

namespace SeparableBounds
namespace Setting2

open Finset

variable {p : Bool → Bool → Bool → Bool → ℝ}

/-! ## Definitions -/

/-- `cw2 a_y a q = Pr{Y(a_y, L(a), M(a, L(a))) = 1}`. -/
def cw2 (aY a : Bool) (q : RT2 → ℝ) : ℝ :=
  ∑ r, if r.Y aY (r.M a (r.L a)) (r.L a) = 𝟙 then q r else 0

/-- The natural indirect effect `NIE(a_y)` of Setting II. -/
def nie2 (aY : Bool) (q : RT2 → ℝ) : ℝ := cw2 aY 𝟙 q - cw2 aY 𝟘 q

/-- The separable indirect effect `SIE(a_y)` of Setting II. -/
def sie2 (aY : Bool) (Q : XRT2 → ℝ) : ℝ := xcw2 aY 𝟙 Q - xcw2 aY 𝟘 Q

/-- The sharp lower bound on `NIE(a)` and `SIE(a)`, in min-overlap form. -/
def nieLB2 (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => ovMin2 p 𝟘 - pY2 p 𝟘
  | 𝟙 => pY2 p 𝟙 - ovMax2 p 𝟙

/-- The sharp upper bound on `NIE(a)` and `SIE(a)`, in min-overlap form. -/
def nieUB2 (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => ovMax2 p 𝟘 - pY2 p 𝟘
  | 𝟙 => pY2 p 𝟙 - ovMin2 p 𝟙

lemma cw2_eq_xcw2 (q : RT2 → ℝ) (aY a : Bool) : cw2 aY a q = xcw2 aY a (pull2 q) :=
  (xcw2_pull2 q aY a).symm

lemma cw2_self {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) (a : Bool) : cw2 a a q = pY2 p a := by
  rw [cw2_eq_xcw2]; exact xcw2_diag (FjointX2_subset_FpopX2 (pull2_mem hq)).1 a

lemma cw2_mem {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) (b : Bool) :
    ovMin2 p b ≤ cw2 b (!b) q ∧ cw2 b (!b) q ≤ ovMax2 p b := by
  rw [cw2_eq_xcw2]; exact xcw2_mem (FjointX2_subset_FpopX2 (pull2_mem hq)) b

/-- `NDE(a, a, a) = Pr{Y(1, K(a)) = 1} - Pr{Y(0, K(a)) = 1}`. -/
lemma nde2_diag_eq_cw2 (a : Bool) (q : RT2 → ℝ) : nde2 a a a q = cw2 𝟙 a q - cw2 𝟘 a q := by
  simp only [nde2, ndeCoeff2, cw2, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]

/-- The attainable values of any objective under total randomization are those
under fully-joint randomization. -/
theorem tot2_values_eq (g : (RT2 → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ Ftot2 p, g (mix2 lam qq) = t} = {t | ∃ q ∈ Fjoint2 p, g q = t} :=
  values_eq_of_mixOf_image (mix2_image_Ftot2 hlam) g

/-! ## The cross-world probability -/

/-- **The lower limit `ovMin2 p b` on `Pr{Y(b, K(1 - b)) = 1}` is sharp** under
fully-joint randomization and consistency. -/
theorem cw2_isLeast (hp : IsObs2 p) (b : Bool) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, cw2 b (!b) q = t} (ovMin2 p b) := by
  obtain ⟨q, hq, hX⟩ := exists_wq2 hp b 𝟙
  rw [if_pos rfl, ← cw2_eq_xcw2] at hX
  exact isLeast_of_attain ⟨q, hq, le_antisymm hX (cw2_mem hq b).1⟩ fun q hq => (cw2_mem hq b).1

/-- **The upper limit `ovMax2 p b` is sharp.** -/
theorem cw2_isGreatest (hp : IsObs2 p) (b : Bool) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, cw2 b (!b) q = t} (ovMax2 p b) := by
  obtain ⟨q, hq, hX⟩ := exists_wq2 hp b 𝟘
  rw [if_neg (by decide), ← cw2_eq_xcw2] at hX
  exact isGreatest_of_attain ⟨q, hq, le_antisymm (cw2_mem hq b).2 hX⟩
    fun q hq => (cw2_mem hq b).2

theorem xcw2_joint_isLeast (hp : IsObs2 p) (b : Bool) :
    IsLeast {t | ∃ Q ∈ FjointX2 p, xcw2 b (!b) Q = t} (ovMin2 p b) := by
  obtain ⟨⟨q, hq, hv⟩, _⟩ := cw2_isLeast hp b
  exact isLeast_of_attain ⟨pull2 q, pull2_mem hq, by rw [← cw2_eq_xcw2, hv]⟩
    fun Q hQ => (xcw2_mem (FjointX2_subset_FpopX2 hQ) b).1

theorem xcw2_joint_isGreatest (hp : IsObs2 p) (b : Bool) :
    IsGreatest {t | ∃ Q ∈ FjointX2 p, xcw2 b (!b) Q = t} (ovMax2 p b) := by
  obtain ⟨⟨q, hq, hv⟩, _⟩ := cw2_isGreatest hp b
  exact isGreatest_of_attain ⟨pull2 q, pull2_mem hq, by rw [← cw2_eq_xcw2, hv]⟩
    fun Q hQ => (xcw2_mem (FjointX2_subset_FpopX2 hQ) b).2

theorem xcw2_pop_isLeast (hp : IsObs2 p) (b : Bool) :
    IsLeast {t | ∃ Q ∈ FpopX2 p, xcw2 b (!b) Q = t} (ovMin2 p b) := by
  obtain ⟨⟨q, hq, hv⟩, _⟩ := cw2_isLeast hp b
  exact isLeast_of_attain
    ⟨pull2 q, FjointX2_subset_FpopX2 (pull2_mem hq), by rw [← cw2_eq_xcw2, hv]⟩
    fun Q hQ => (xcw2_mem hQ b).1

theorem xcw2_pop_isGreatest (hp : IsObs2 p) (b : Bool) :
    IsGreatest {t | ∃ Q ∈ FpopX2 p, xcw2 b (!b) Q = t} (ovMax2 p b) := by
  obtain ⟨⟨q, hq, hv⟩, _⟩ := cw2_isGreatest hp b
  exact isGreatest_of_attain
    ⟨pull2 q, FjointX2_subset_FpopX2 (pull2_mem hq), by rw [← cw2_eq_xcw2, hv]⟩
    fun Q hQ => (xcw2_mem hQ b).2

/-! ## The indirect effects in terms of the cross-world probability -/

lemma nie2_zero {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) : nie2 𝟘 q = cw2 𝟘 (!𝟘) q - pY2 p 𝟘 := by
  rw [nie2, cw2_self hq 𝟘]; rfl

lemma nie2_one {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) : nie2 𝟙 q = pY2 p 𝟙 - cw2 𝟙 (!𝟙) q := by
  rw [nie2, cw2_self hq 𝟙]; rfl

lemma sie2_zero {Q : XRT2 → ℝ} (hQ : Q ∈ FobsX2 p) : sie2 𝟘 Q = xcw2 𝟘 (!𝟘) Q - pY2 p 𝟘 := by
  rw [sie2, xcw2_diag hQ 𝟘]; rfl

lemma sie2_one {Q : XRT2 → ℝ} (hQ : Q ∈ FobsX2 p) : sie2 𝟙 Q = pY2 p 𝟙 - xcw2 𝟙 (!𝟙) Q := by
  rw [sie2, xcw2_diag hQ 𝟙]; rfl

/-! ## Sharp bounds -/

section Theorems

variable (hp : IsObs2 p) (a : Bool) {lam : ℝ}
include hp

/-- **Sharp lower bound on `NIE(a)`** under fully-joint randomization and
consistency. -/
theorem nie2_isLeast : IsLeast {t | ∃ q ∈ Fjoint2 p, nie2 a q = t} (nieLB2 p a) := by
  cases a
  · exact isLeast_shift (g := cw2 𝟘 (!𝟘)) (fun q hq => nie2_zero hq) (cw2_isLeast hp 𝟘)
  · exact isLeast_flip (g := cw2 𝟙 (!𝟙)) (fun q hq => nie2_one hq) (cw2_isGreatest hp 𝟙)

/-- **Sharp upper bound on `NIE(a)`.** -/
theorem nie2_isGreatest : IsGreatest {t | ∃ q ∈ Fjoint2 p, nie2 a q = t} (nieUB2 p a) := by
  cases a
  · exact isGreatest_shift (g := cw2 𝟘 (!𝟘)) (fun q hq => nie2_zero hq) (cw2_isGreatest hp 𝟘)
  · exact isGreatest_flip (g := cw2 𝟙 (!𝟙)) (fun q hq => nie2_one hq) (cw2_isLeast hp 𝟙)

theorem nie2_tot_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Ftot2 p, nie2 a (mix2 lam qq) = t} (nieLB2 p a) := by
  rw [tot2_values_eq (nie2 a) hlam]; exact nie2_isLeast hp a

theorem nie2_tot_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Ftot2 p, nie2 a (mix2 lam qq) = t} (nieUB2 p a) := by
  rw [tot2_values_eq (nie2 a) hlam]; exact nie2_isGreatest hp a

theorem nie2_sw_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Fsw2 p, nie2 a (mix2 lam qq) = t} (nieLB2 p a) := by
  rw [sw2_values_eq (nie2 a) hlam]; exact nie2_isLeast hp a

theorem nie2_sw_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Fsw2 p, nie2 a (mix2 lam qq) = t} (nieUB2 p a) := by
  rw [sw2_values_eq (nie2 a) hlam]; exact nie2_isGreatest hp a

/-- **`SIE(a)` under the individual-level exclusions, lower bound** (the
indirect-effect half of Result 5). -/
theorem sie2_joint_isLeast : IsLeast {t | ∃ Q ∈ FjointX2 p, sie2 a Q = t} (nieLB2 p a) := by
  cases a
  · exact isLeast_shift (g := xcw2 𝟘 (!𝟘))
      (fun Q hQ => sie2_zero (FjointX2_subset_FpopX2 hQ).1) (xcw2_joint_isLeast hp 𝟘)
  · exact isLeast_flip (g := xcw2 𝟙 (!𝟙))
      (fun Q hQ => sie2_one (FjointX2_subset_FpopX2 hQ).1) (xcw2_joint_isGreatest hp 𝟙)

theorem sie2_joint_isGreatest :
    IsGreatest {t | ∃ Q ∈ FjointX2 p, sie2 a Q = t} (nieUB2 p a) := by
  cases a
  · exact isGreatest_shift (g := xcw2 𝟘 (!𝟘))
      (fun Q hQ => sie2_zero (FjointX2_subset_FpopX2 hQ).1) (xcw2_joint_isGreatest hp 𝟘)
  · exact isGreatest_flip (g := xcw2 𝟙 (!𝟙))
      (fun Q hQ => sie2_one (FjointX2_subset_FpopX2 hQ).1) (xcw2_joint_isLeast hp 𝟙)

theorem sie2_sw_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FswX2 p, sie2 a (mixX2 lam QQ) = t} (nieLB2 p a) := by
  rw [swX2_values_eq (sie2 a) hlam]; exact sie2_joint_isLeast hp a

theorem sie2_sw_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FswX2 p, sie2 a (mixX2 lam QQ) = t} (nieUB2 p a) := by
  rw [swX2_values_eq (sie2 a) hlam]; exact sie2_joint_isGreatest hp a

/-- **`SIE(a)` under `sep2` and `sep2K`, lower bound** (the indirect-effect
counterpart of Theorem 4, single-law program). -/
theorem sie2_pop_isLeast : IsLeast {t | ∃ Q ∈ FpopX2 p, sie2 a Q = t} (nieLB2 p a) := by
  cases a
  · exact isLeast_shift (g := xcw2 𝟘 (!𝟘)) (fun Q hQ => sie2_zero hQ.1) (xcw2_pop_isLeast hp 𝟘)
  · exact isLeast_flip (g := xcw2 𝟙 (!𝟙)) (fun Q hQ => sie2_one hQ.1)
      (xcw2_pop_isGreatest hp 𝟙)

theorem sie2_pop_isGreatest : IsGreatest {t | ∃ Q ∈ FpopX2 p, sie2 a Q = t} (nieUB2 p a) := by
  cases a
  · exact isGreatest_shift (g := xcw2 𝟘 (!𝟘)) (fun Q hQ => sie2_zero hQ.1)
      (xcw2_pop_isGreatest hp 𝟘)
  · exact isGreatest_flip (g := xcw2 𝟙 (!𝟙)) (fun Q hQ => sie2_one hQ.1)
      (xcw2_pop_isLeast hp 𝟙)

/-- **The indirect-effect counterpart of Theorem 4 under total randomization.** -/
theorem sie2_totPop_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FtotPopX2 p lam, sie2 a (mixX2 lam QQ) = t} (nieLB2 p a) := by
  rw [totPopX2_values_eq (sie2 a) hlam]; exact sie2_pop_isLeast hp a

theorem sie2_totPop_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FtotPopX2 p lam, sie2 a (mixX2 lam QQ) = t} (nieUB2 p a) := by
  rw [totPopX2_values_eq (sie2 a) hlam]; exact sie2_pop_isGreatest hp a

/-- **The indirect-effect counterpart of Theorem 4 under partial-joint
randomization.** -/
theorem sie2_swPop_isLeast (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FswPopX2 p lam, sie2 a (mixX2 lam QQ) = t} (nieLB2 p a) := by
  rw [swPopX2_values_eq (sie2 a) hlam]; exact sie2_pop_isLeast hp a

theorem sie2_swPop_isGreatest (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FswPopX2 p lam, sie2 a (mixX2 lam QQ) = t} (nieUB2 p a) := by
  rw [swPopX2_values_eq (sie2 a) hlam]; exact sie2_pop_isGreatest hp a

end Theorems

/-! ## Decomposition of the total effect -/

/-- `NDE(1, 1, 1) + NIE(0) = Pr(Y = 1 ∣ A = 1) - Pr(Y = 1 ∣ A = 0)`. -/
lemma nde2_add_nie2 {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) :
    nde2 𝟙 𝟙 𝟙 q + nie2 𝟘 q = pY2 p 𝟙 - pY2 p 𝟘 := by
  rw [nde2_diag_eq_cw2, nie2, cw2_self hq 𝟙, cw2_self hq 𝟘]; ring

/-- `NDE(0, 0, 0) + NIE(1) = Pr(Y = 1 ∣ A = 1) - Pr(Y = 1 ∣ A = 0)`. -/
lemma nde2_add_nie2' {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) :
    nde2 𝟘 𝟘 𝟘 q + nie2 𝟙 q = pY2 p 𝟙 - pY2 p 𝟘 := by
  rw [nde2_diag_eq_cw2, nie2, cw2_self hq 𝟙, cw2_self hq 𝟘]; ring

/-- `SDE(1, 1) + SIE(0) = Pr(Y = 1 ∣ A = 1) - Pr(Y = 1 ∣ A = 0)`. -/
lemma sde2_add_sie2 {Q : XRT2 → ℝ} (hQ : Q ∈ FobsX2 p) :
    sde2 𝟙 𝟙 Q + sie2 𝟘 Q = pY2 p 𝟙 - pY2 p 𝟘 := by
  rw [sde2_eq_xcw2, sie2, xcw2_diag hQ 𝟙, xcw2_diag hQ 𝟘]; ring

/-- `SDE(0, 0) + SIE(1) = Pr(Y = 1 ∣ A = 1) - Pr(Y = 1 ∣ A = 0)`. -/
lemma sde2_add_sie2' {Q : XRT2 → ℝ} (hQ : Q ∈ FobsX2 p) :
    sde2 𝟘 𝟘 Q + sie2 𝟙 Q = pY2 p 𝟙 - pY2 p 𝟘 := by
  rw [sde2_eq_xcw2, sie2, xcw2_diag hQ 𝟙, xcw2_diag hQ 𝟘]; ring

/-! ## The printed displays -/

/-- The printed lower bounds `eq:bounds_SIE_II_0` (`a = 0`) and
`eq:bounds_SIE_II_1` (`a = 1`), with `p_{yml·a} = p a l m y`. -/
def sieLB2print (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 =>
    max (max (max (max (-p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟙 𝟙)
      (-2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟙 𝟙))
      (-2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙))
      (-2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙))
      (-1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘)
  | 𝟙 =>
    max (max (max (max (-p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘)
      (-p 𝟘 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙))
      (-1 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙))
      (-1 - p 𝟙 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙))
      (-1 + p 𝟘 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 + p 𝟘 𝟘 𝟘 𝟙)

/-- The printed upper bounds `eq:bounds_SIE_II_0` and `eq:bounds_SIE_II_1`. -/
def sieUB2print (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 =>
    min (min (min (min (1 - p 𝟙 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟙)
      (p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘))
      (1 + p 𝟘 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙))
      (1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙))
      (p 𝟘 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙)
  | 𝟙 =>
    min (min (min (min (2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙)
      (1 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘))
      (2 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟙))
      (2 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟙 𝟙))
      (p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟙 𝟙)

theorem sieLB2print_eq (hp : IsObs2 p) (a : Bool) : sieLB2print p a = nieLB2 p a := by
  have h0 := total_expand2 hp 𝟘
  have h1 := total_expand2 hp 𝟙
  cases a
  · simp only [sieLB2print, nieLB2, ovMin2, ovDef2, ovTerm2, pK2, pY2, Fintype.sum_bool,
      Bool.not_false, bmax_sub]
    branch_eq
  · simp only [nieLB2, ovMax2]
    rw [bsub_one_sub]
    simp only [sieLB2print, ovDef2, ovTerm2, pK2, pY2, Fintype.sum_bool, Bool.not_true,
      bmax_sub]
    branch_eq

theorem sieUB2print_eq (hp : IsObs2 p) (a : Bool) : sieUB2print p a = nieUB2 p a := by
  have h0 := total_expand2 hp 𝟘
  have h1 := total_expand2 hp 𝟙
  cases a
  · simp only [nieUB2, ovMax2]
    rw [bsub_sub]
    simp only [sieUB2print, ovDef2, ovTerm2, pK2, pY2, Fintype.sum_bool, Bool.not_false,
      bsub_max]
    branch_eq
  · simp only [sieUB2print, nieUB2, ovMin2, ovDef2, ovTerm2, pK2, pY2, Fintype.sum_bool,
      Bool.not_true, bsub_max]
    branch_eq

/-- **`SIE(a)` under `sep2` and `sep2K`, printed lower bound.** -/
theorem sie2_pop_isLeast_print (hp : IsObs2 p) (a : Bool) :
    IsLeast {t | ∃ Q ∈ FpopX2 p, sie2 a Q = t} (sieLB2print p a) := by
  rw [sieLB2print_eq hp]; exact sie2_pop_isLeast hp a

/-- **`SIE(a)` under `sep2` and `sep2K`, printed upper bound.** -/
theorem sie2_pop_isGreatest_print (hp : IsObs2 p) (a : Bool) :
    IsGreatest {t | ∃ Q ∈ FpopX2 p, sie2 a Q = t} (sieUB2print p a) := by
  rw [sieUB2print_eq hp]; exact sie2_pop_isGreatest hp a

end Setting2
end SeparableBounds
