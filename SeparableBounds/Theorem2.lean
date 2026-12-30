import SeparableBounds.Result2

/-!
# Theorem 2: the separable direct effect under the population-level exclusions

> **Theorem 2** (`thm:I_T5c`). Under the assumptions of (i) known `A, M, Y`
> ordering, consistency, determinism, population-level separability `sep1`, and
> (ii) partial-joint randomization `eq:Rsw` or total-randomization `totR1`, the
> sharp bounds for `SDE(a_m)` are equal to the bounds given in Sjölander (2009).

This is Section `app:align_pop` of the Supplementary Materials.  The expanded
response type `XRT` is now unrestricted: `M` may respond to `A^Y` and `Y` to
`A^M`, provided only that the *marginal laws* do not (`SepPop`, equation `sep1`).
The two estimands are then different linear functionals, so the program
identity of `SeparableBounds.Result2` is unavailable; what survives is that the
two have the same extremes, and the proof is a sandwich:

* *validity* (`xcw_mem`): the off-diagonal term `T = Pr{Y(A^M = 1-a, A^Y = a) = 1}`
  is bounded by Fréchet inequalities in `κ_m = Pr(M = m ∣ A = 1-a)` and
  `θ_m = Pr{Y(a, m) = 1}`, which `sep1` ties to the arms, and both limits are
  taken branch by branch, so the "at most one branch is positive" collapse of
  the Supplementary Materials is not needed;
* *attainment*: the individual-level exclusions imply the population-level ones
  (`FjointX_subset_FpopX`), so the witnesses of Result 2 are feasible here.

The argument uses each arm only through its observed-data equation, so it is
run on `FpopX`, the single-law program, and the two randomization tiers are
reduced to it by the crossing step (`mixX_image_FtotPopX`,
`mixX_image_FswPopX`).  Unlike the individual-level case, `sep1` constrains the
*population* law, so it is imposed on the `π`-mixture of the two arms; the
feasible pairs depend on `π`, but their mixtures do not.
-/

namespace SeparableBounds

open Finset

variable {p : Bool → Bool → Bool → ℝ}

/-! ### The population-level program -/

/-- **The population-level exclusions `sep1`**: the marginal laws of
`M(A^M = a_m, A^Y = a_y)` and `Y(A^M = a_m, A^Y = a_y, M = m)` do not depend on
the component they should not respond to.  Under determinism the unexpanded
`M(a_m)` and `Y(a_y, m)` are the diagonal counterfactuals. -/
def SepPop (Q : XRT → ℝ) : Prop :=
  (∀ aM aY m, prob Q (fun R => R.M aM aY = m) = prob Q (fun R => R.M aM aM = m)) ∧
  (∀ aY aM m y, prob Q (fun R => R.Y aY aM m = y) = prob Q (fun R => R.Y aY aY m = y))

/-- Laws on `XRT` compatible with both arms' observed data under determinism. -/
def FobsX (p : Bool → Bool → Bool → ℝ) : Set (XRT → ℝ) :=
  {Q | (∀ R, 0 ≤ Q R) ∧ (∑ R, Q R = 1) ∧ ∀ a m y, xobs Q a m y = p a m y}

/-- The feasible set under consistency, determinism and `sep1`, with one law
for both arms. -/
def FpopX (p : Bool → Bool → Bool → ℝ) : Set (XRT → ℝ) := {Q | Q ∈ FobsX p ∧ SepPop Q}

lemma sepPop_of_support {Q : XRT → ℝ} (h : ∀ R, ¬ Separable R → Q R = 0) : SepPop Q := by
  have hs : ∀ R, Q R ≠ 0 → Separable R := fun R hR => by
    by_contra hc; exact hR (h R hc)
  exact ⟨fun aM aY m => prob_congr fun R hR => by
      show R.M aM aY = m ↔ R.M aM aM = m
      rw [(hs R hR).1 aM aY aM],
    fun aY aM m y => prob_congr fun R hR => by
      show R.Y aY aM m = y ↔ R.Y aY aY m = y
      rw [(hs R hR).2 aY aM aY m]⟩

/-- `ILsep1` implies `sep1`. -/
lemma FjointX_subset_FpopX : FjointX p ⊆ FpopX p :=
  fun _ ⟨hn, hs, hz, ho⟩ => ⟨⟨hn, hs, ho⟩, sepPop_of_support hz⟩

lemma xobs_eq_prob (Q : XRT → ℝ) (a m y : Bool) :
    xobs Q a m y = prob Q (fun R => R.M a a = m ∧ R.Y a a m = y) := by
  rw [prob_eq_sum_filter]; rfl

lemma probM_diag {Q : XRT → ℝ} (hQ : Q ∈ FobsX p) (b m : Bool) :
    prob Q (fun R => R.M b b = m) = pM p b m := by
  rw [prob_split (fun R => R.Y b b m), pM]
  exact sum_congr rfl fun y _ => by rw [← hQ.2.2 b m y, xobs_eq_prob]

/-! ### Validity -/

/-- `xcw a_y a_m Q = Pr{Y(A^M = a_m, A^Y = a_y) = 1}`. -/
def xcw (aY aM : Bool) (Q : XRT → ℝ) : ℝ := prob Q (fun R => R.Y aY aM (R.M aM aY) = 𝟙)

lemma sde_eq_xcw (a : Bool) (Q : XRT → ℝ) : sde a Q = xcw 𝟙 a Q - xcw 𝟘 a Q := by
  simp only [sde, sdeCoeff, xcw, prob, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]

/-- The diagonal term is identified. -/
lemma xcw_diag {Q : XRT → ℝ} (hQ : Q ∈ FobsX p) (a : Bool) : xcw a a Q = pY p a := by
  rw [xcw, prob_split (fun R => R.M a a), pY]
  refine sum_congr rfl fun m _ => ?_
  rw [← hQ.2.2 a m 𝟙, xobs_eq_prob]
  refine prob_congr fun R _ => ?_
  show (R.Y a a (R.M a a) = 𝟙 ∧ R.M a a = m) ↔ (R.M a a = m ∧ R.Y a a m = 𝟙)
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h1⟩; exact ⟨h1, rfl⟩

/-- The Fréchet lower limit on one summand of `T`, equation `eq:Tpopopt`. -/
lemma xcw_ge {Q : XRT → ℝ} (hQ : Q ∈ FpopX p) (a m : Bool) :
    pM p (!a) m + p a m 𝟙 - 1 ≤ xcw a (!a) Q := by
  obtain ⟨⟨hn, hs, ho⟩, hM, hY⟩ := hQ
  have h1 := prob_and_ge (P := fun R => R.M (!a) a = m) (P' := fun R => R.Y a (!a) m = 𝟙) hn hs
  have h2 : prob Q (fun R => R.M (!a) a = m) = pM p (!a) m := by
    rw [hM (!a) a m]; exact probM_diag ⟨hn, hs, ho⟩ _ _
  have h3 : p a m 𝟙 ≤ prob Q (fun R => R.Y a (!a) m = 𝟙) := by
    rw [hY a (!a) m 𝟙, ← ho a m 𝟙, xobs_eq_prob]; exact prob_mono hn fun R h => h.2
  have h4 : prob Q (fun R => R.M (!a) a = m ∧ R.Y a (!a) m = 𝟙) ≤ xcw a (!a) Q :=
    prob_mono hn fun R ⟨h, h'⟩ => by show R.Y a (!a) (R.M (!a) a) = 𝟙; rw [h]; exact h'
  linarith

/-- The Fréchet upper limit on `T`, one branch per value of `m`. -/
lemma xcw_le {Q : XRT → ℝ} (hQ : Q ∈ FpopX p) (a m : Bool) :
    xcw a (!a) Q ≤ 1 - p a m 𝟘 + pM p (!a) (!m) := by
  obtain ⟨⟨hn, hs, ho⟩, hM, hY⟩ := hQ
  have h1 : xcw a (!a) Q ≤
      prob Q (fun R => R.Y a (!a) m = 𝟙) + prob Q (fun R => R.M (!a) a = !m) :=
    prob_le_add hn fun R h => by
      by_cases hm : R.M (!a) a = m
      · left; rw [← hm]; exact h
      · right; revert hm; cases R.M (!a) a <;> cases m <;> simp
  have h2 : prob Q (fun R => R.M (!a) a = !m) = pM p (!a) (!m) := by
    rw [hM (!a) a (!m)]; exact probM_diag ⟨hn, hs, ho⟩ _ _
  have h3 : prob Q (fun R => R.Y a (!a) m = 𝟙) ≤ 1 - p a m 𝟘 := by
    rw [hY a (!a) m 𝟙, ← ho a m 𝟘, xobs_eq_prob, ← prob_not hs]
    exact prob_mono hn fun R h ⟨_, h'⟩ => by rw [h] at h'; exact absurd h' (by decide)
  linarith

/-- **The sandwich's outer interval.**  Under `sep1` the off-diagonal term lies
between the sharp limits of the cross-world probability of Theorem 1. -/
theorem xcw_mem (hp : IsObs p) {Q : XRT → ℝ} (hQ : Q ∈ FpopX p) (a : Bool) :
    cwMin p a ≤ xcw a (!a) Q ∧ xcw a (!a) Q ≤ cwMax p a := by
  have l1 := xcw_ge hQ a 𝟙
  have l0 := xcw_ge hQ a 𝟘
  have u1 := xcw_le hQ a 𝟙
  have u0 := xcw_le hQ a 𝟘
  have hpm := pM_add_pM hp (!a)
  have h01 : xcw a (!a) Q ≤ 1 := prob_le_one hQ.1.1 hQ.1.2.1
  simp only [Bool.not_true, Bool.not_false] at u1 u0
  refine ⟨max_le (prob_nonneg hQ.1.1) (max_le (by linarith) (by linarith)), ?_⟩
  rw [cwMax]
  have : max 0 (max (p a 𝟙 𝟘 - pM p (!a) 𝟘) (p a 𝟘 𝟘 - pM p (!a) 𝟙)) ≤ 1 - xcw a (!a) Q :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

/-! ### Sharp bounds on the single-law program -/

theorem thm2_joint_isLeast (hp : IsObs p) (a : Bool) :
    IsLeast {t | ∃ Q ∈ FpopX p, sde a Q = t} (sjLB p a) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨q, hq, hv⟩, _⟩ := thm1_isLeast hp a
    exact ⟨pull q, FjointX_subset_FpopX (pull_mem hq), by rw [sde_pull, hv]⟩
  · rintro t ⟨Q, hQ, rfl⟩
    rw [sde_eq_xcw]
    cases a
    · have h := (xcw_mem hp hQ 𝟙).1
      simp only [Bool.not_true] at h
      rw [xcw_diag hQ.1 𝟘]; linarith [sjLB_bridge_false hp]
    · have h := (xcw_mem hp hQ 𝟘).2
      simp only [Bool.not_false] at h
      rw [xcw_diag hQ.1 𝟙]; linarith [sjLB_bridge_true hp]

theorem thm2_joint_isGreatest (hp : IsObs p) (a : Bool) :
    IsGreatest {t | ∃ Q ∈ FpopX p, sde a Q = t} (sjUB p a) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨q, hq, hv⟩, _⟩ := thm1_isGreatest hp a
    exact ⟨pull q, FjointX_subset_FpopX (pull_mem hq), by rw [sde_pull, hv]⟩
  · rintro t ⟨Q, hQ, rfl⟩
    rw [sde_eq_xcw]
    cases a
    · have h := (xcw_mem hp hQ 𝟙).2
      simp only [Bool.not_true] at h
      rw [xcw_diag hQ.1 𝟘]; linarith [sjUB_bridge_false hp]
    · have h := (xcw_mem hp hQ 𝟘).1
      simp only [Bool.not_false] at h
      rw [xcw_diag hQ.1 𝟙]; linarith [sjUB_bridge_true hp]

/-! ### The two randomization tiers -/

/-- The feasible pairs under total randomization `totR1`, consistency,
determinism and `sep1` on the `π`-mixture.  Under determinism the natural values
`{M(a), Y(a)}` are read off the diagonal, so their cells are the `xobs` cells. -/
def FtotPopX (p : Bool → Bool → Bool → ℝ) (lam : ℝ) : Set ((XRT → ℝ) × (XRT → ℝ)) :=
  {QQ | (∀ R, 0 ≤ QQ.1 R) ∧ (∀ R, 0 ≤ QQ.2 R) ∧ (∑ R, QQ.1 R = 1) ∧ (∑ R, QQ.2 R = 1) ∧
        (∀ m y, xobs QQ.1 𝟘 m y = p 𝟘 m y) ∧ (∀ m y, xobs QQ.2 𝟙 m y = p 𝟙 m y) ∧
        (∀ a m y, xobs QQ.1 a m y = xobs QQ.2 a m y) ∧ SepPop (mixX lam QQ)}

/-- The feasible pairs under partial-joint randomization `eq:Rsw` in place of
`totR1`. -/
def FswPopX (p : Bool → Bool → Bool → ℝ) (lam : ℝ) : Set ((XRT → ℝ) × (XRT → ℝ)) :=
  {QQ | (∀ R, 0 ≤ QQ.1 R) ∧ (∀ R, 0 ≤ QQ.2 R) ∧ (∑ R, QQ.1 R = 1) ∧ (∑ R, QQ.2 R = 1) ∧
        (∀ m y, xobs QQ.1 𝟘 m y = p 𝟘 m y) ∧ (∀ m y, xobs QQ.2 𝟙 m y = p 𝟙 m y) ∧
        (∀ astar mstar m y, xswMass QQ.1 astar mstar m y = xswMass QQ.2 astar mstar m y) ∧
        SepPop (mixX lam QQ)}

lemma FswPopX_subset_FtotPopX {lam : ℝ} : FswPopX p lam ⊆ FtotPopX p lam :=
  fun _ ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨h0, h1, h2, h3, h4, h5, fun a m y => h6 a m m y, h7⟩

lemma FtotPopX_fst_mem {lam : ℝ} {QQ : (XRT → ℝ) × (XRT → ℝ)} (h : QQ ∈ FtotPopX p lam) :
    QQ.1 ∈ FobsX p := by
  obtain ⟨hn0, _, hs0, _, ho0, ho1, htie, _⟩ := h
  refine ⟨hn0, hs0, fun a m y => ?_⟩
  cases a
  · exact ho0 m y
  · rw [htie]; exact ho1 m y

lemma FtotPopX_snd_mem {lam : ℝ} {QQ : (XRT → ℝ) × (XRT → ℝ)} (h : QQ ∈ FtotPopX p lam) :
    QQ.2 ∈ FobsX p := by
  obtain ⟨_, hn1, _, hs1, ho0, ho1, htie, _⟩ := h
  refine ⟨hn1, hs1, fun a m y => ?_⟩
  cases a
  · rw [← htie]; exact ho0 m y
  · exact ho1 m y

lemma FobsX_mix_mem {Q₀ Q₁ : XRT → ℝ} (h₀ : Q₀ ∈ FobsX p) (h₁ : Q₁ ∈ FobsX p)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : mixOf lam (Q₀, Q₁) ∈ FobsX p := by
  obtain ⟨hl0, hl1⟩ := hlam
  refine ⟨fun R => ?_, ?_, fun a m y => ?_⟩
  · have e : mixOf lam (Q₀, Q₁) R = (1 - lam) * Q₀ R + lam * Q₁ R := rfl
    have := h₀.1 R; have := h₁.1 R
    rw [e]; exact add_nonneg (by positivity) (by positivity)
  · have e : ∑ R, mixOf lam (Q₀, Q₁) R = ∑ R, ((1 - lam) * Q₀ R + lam * Q₁ R) := rfl
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₀.2.1, h₁.2.1]
    ring
  · have e : xobs (mixOf lam (Q₀, Q₁)) a m y
        = ∑ R ∈ xobsCell a m y, ((1 - lam) * Q₀ R + lam * Q₁ R) := rfl
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show (∑ R ∈ xobsCell a m y, Q₀ R) = p a m y from h₀.2.2 a m y,
      show (∑ R ∈ xobsCell a m y, Q₁ R) = p a m y from h₁.2.2 a m y]
    ring

/-- Under total randomization the attainable population laws are exactly
`FpopX`, for every `π`. -/
theorem mixX_image_FtotPopX {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mixX lam '' FtotPopX p lam = FpopX p := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨QQ, hQQ, rfl⟩
    exact ⟨FobsX_mix_mem (FtotPopX_fst_mem hQQ) (FtotPopX_snd_mem hQQ) hlam, hQQ.2.2.2.2.2.2.2⟩
  · intro Q hQ
    have hd : mixX lam (Q, Q) = Q := mixOf_diag lam Q
    exact ⟨(Q, Q), ⟨hQ.1.1, hQ.1.1, hQ.1.2.1, hQ.1.2.1, fun m y => hQ.1.2.2 𝟘 m y,
      fun m y => hQ.1.2.2 𝟙 m y, fun _ _ _ => rfl, by rw [hd]; exact hQ.2⟩, hd⟩

/-- The same under partial-joint randomization. -/
theorem mixX_image_FswPopX {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mixX lam '' FswPopX p lam = FpopX p := by
  apply Set.eq_of_subset_of_subset
  · rw [← mixX_image_FtotPopX hlam]
    exact Set.image_mono FswPopX_subset_FtotPopX
  · intro Q hQ
    have hd : mixX lam (Q, Q) = Q := mixOf_diag lam Q
    exact ⟨(Q, Q), ⟨hQ.1.1, hQ.1.1, hQ.1.2.1, hQ.1.2.1, fun m y => hQ.1.2.2 𝟘 m y,
      fun m y => hQ.1.2.2 𝟙 m y, fun _ _ _ _ => rfl, by rw [hd]; exact hQ.2⟩, hd⟩

theorem totPopX_values_eq (g : (XRT → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ QQ ∈ FtotPopX p lam, g (mixX lam QQ) = t} = {t | ∃ Q ∈ FpopX p, g Q = t} :=
  values_eq_of_mixOf_image (mixX_image_FtotPopX hlam) g

theorem swPopX_values_eq (g : (XRT → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ QQ ∈ FswPopX p lam, g (mixX lam QQ) = t} = {t | ∃ Q ∈ FpopX p, g Q = t} :=
  values_eq_of_mixOf_image (mixX_image_FswPopX hlam) g

/-! ### Theorem 2 -/

/-- **Theorem 2 under total randomization, lower bound.**  Under consistency,
determinism, `sep1` and `totR1`, for every allocation ratio `π`, the sharp lower
bound on `SDE(a)` is the Sjölander (2009) lower bound. -/
theorem thm2_tot_isLeast (hp : IsObs p) (a : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FtotPopX p lam, sde a (mixX lam QQ) = t} (sjLB p a) := by
  rw [totPopX_values_eq (sde a) hlam]; exact thm2_joint_isLeast hp a

/-- **Theorem 2 under total randomization, upper bound.** -/
theorem thm2_tot_isGreatest (hp : IsObs p) (a : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FtotPopX p lam, sde a (mixX lam QQ) = t} (sjUB p a) := by
  rw [totPopX_values_eq (sde a) hlam]; exact thm2_joint_isGreatest hp a

/-- **Theorem 2 under partial-joint randomization, lower bound.** -/
theorem thm2_sw_isLeast (hp : IsObs p) (a : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FswPopX p lam, sde a (mixX lam QQ) = t} (sjLB p a) := by
  rw [swPopX_values_eq (sde a) hlam]; exact thm2_joint_isLeast hp a

/-- **Theorem 2 under partial-joint randomization, upper bound.** -/
theorem thm2_sw_isGreatest (hp : IsObs p) (a : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FswPopX p lam, sde a (mixX lam QQ) = t} (sjUB p a) := by
  rw [swPopX_values_eq (sde a) hlam]; exact thm2_joint_isGreatest hp a

end SeparableBounds
