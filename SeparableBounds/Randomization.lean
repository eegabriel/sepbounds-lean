import SeparableBounds.Theorem1

/-!
# Theorem 1 under partial-joint and total randomization

> **Theorem 1** (`thm:I_T3`). Under the assumptions of (i) fully-joint
> randomization `eq:Rjoint`, partial-joint randomization `eq:Rsw` or
> total-randomization `totR1`, and (ii) known `A, M, Y` ordering and consistency,
> the sharp bounds for `NDE(a)` are the bounds given in Sjölander (2009).

`SeparableBounds.Theorem1` proves the fully-joint case.  This file proves the
other two tiers, by the argument of Section `app:elim` of the Supplementary
Materials.

Neither weaker assumption requires the two arms to carry the same response-type
law, so the decision variables are the pair `(q⁰, q¹)` of arm-conditional laws
`q^a_r = Pr(R = r ∣ A = a)`; each arm's observed-data equation binds only its own
arm, and the estimand is evaluated at the population mixture
`q = (1-π) q⁰ + π q¹`.  The tiers differ in what ties the arms:

* partial-joint randomization `eq:Rsw` makes the law of every single-world pair
  `{M(a*), Y(a*, m*)}` arm-invariant (`Fsw`, equation `eq:swconstraint_I`);
* total randomization `totR1` makes only the law of the natural values
  `{M(a), Y(a)}` arm-invariant (`Ftot`, equation `eq:totconstraint_I`).  Since
  `Y(a) = Y(a, m)` on `{M(a) = m}`, its cells are exactly the observed-data cells.

The whole argument rests on the crossing step, `Ftot_fst_mem` / `Ftot_snd_mem`
(equation `eq:swcrossing`): tying the natural-value cells makes each arm satisfy
the other arm's observed-data equation as well, so each arm-conditional law is
separately feasible for the fully-joint program.  The rest is
`mixOf_image_of_crossing` of `SeparableBounds.Basic`.  `Fsw_subset_Ftot` is the
implication `eq:Rsw` ⟹ `totR1`, and with it the partial-joint tier is a corollary.
-/

namespace SeparableBounds

open Finset

variable {p : Bool → Bool → Bool → ℝ}

/-! ### The partial-joint program -/

/-- The cell of the single-world pair `{M(a*), Y(a*, m*)}`. -/
def swCell (astar mstar m y : Bool) : Finset RT :=
  univ.filter fun r => r.M astar = m ∧ r.Y astar mstar = y

/-- The `q`-mass of a cell of the single-world pair `{M(a*), Y(a*, m*)}`. -/
def swMass (q : RT → ℝ) (astar mstar m y : Bool) : ℝ := ∑ r ∈ swCell astar mstar m y, q r

/-- Taking `m* = m` turns a single-world cell into an observed-data cell: this is
the one step the argument needs. -/
lemma swMass_diag (q : RT → ℝ) (a m y : Bool) : swMass q a m m y = obs q a m y := rfl

/-- The feasible set under partial-joint randomization `eq:Rsw`: a pair of arm-conditional
response-type laws, each binding its own arm's observed-data equation, tied by
the arm-invariance of the law of every single-world pair. -/
def Fsw (p : Bool → Bool → Bool → ℝ) : Set ((RT → ℝ) × (RT → ℝ)) :=
  {qq | (∀ r, 0 ≤ qq.1 r) ∧ (∀ r, 0 ≤ qq.2 r) ∧ (∑ r, qq.1 r = 1) ∧ (∑ r, qq.2 r = 1) ∧
        (∀ m y, obs qq.1 𝟘 m y = p 𝟘 m y) ∧ (∀ m y, obs qq.2 𝟙 m y = p 𝟙 m y) ∧
        (∀ astar mstar m y, swMass qq.1 astar mstar m y = swMass qq.2 astar mstar m y)}

/-- The population law: the `π`-mixture of the two arm-conditional laws. -/
def mix (lam : ℝ) (qq : (RT → ℝ) × (RT → ℝ)) : RT → ℝ := mixOf lam qq

lemma mix_apply (lam : ℝ) (qq : (RT → ℝ) × (RT → ℝ)) (r : RT) :
    mix lam qq r = (1 - lam) * qq.1 r + lam * qq.2 r := rfl

/-! ### The crossing step

Under the single-world tie each arm-conditional law satisfies **both** arms'
observed-data equations, hence is feasible for the joint-randomization program on
its own.  This is equation `eq:swcrossing` of the Supplementary Materials. -/

lemma Fsw_fst_mem {qq : (RT → ℝ) × (RT → ℝ)} (h : qq ∈ Fsw p) : qq.1 ∈ Fjoint p := by
  obtain ⟨hn0, _, hs0, _, ho0, ho1, htie⟩ := h
  refine ⟨hn0, hs0, fun a m y => ?_⟩
  cases a
  · exact ho0 m y
  · rw [← swMass_diag, htie, swMass_diag]; exact ho1 m y

lemma Fsw_snd_mem {qq : (RT → ℝ) × (RT → ℝ)} (h : qq ∈ Fsw p) : qq.2 ∈ Fjoint p := by
  obtain ⟨_, hn1, _, hs1, ho0, ho1, htie⟩ := h
  refine ⟨hn1, hs1, fun a m y => ?_⟩
  cases a
  · rw [← swMass_diag, ← htie, swMass_diag]; exact ho0 m y
  · exact ho1 m y

/-- The joint-randomization feasible set is closed under mixtures: it is the
probability simplex intersected with the affine set the observed-data equations
define. -/
lemma Fjoint_mix_mem {q₀ q₁ : RT → ℝ} (h₀ : q₀ ∈ Fjoint p) (h₁ : q₁ ∈ Fjoint p)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : mixOf lam (q₀, q₁) ∈ Fjoint p := by
  obtain ⟨hl0, hl1⟩ := hlam
  refine ⟨fun r => ?_, ?_, fun a m y => ?_⟩
  · have h0 := Fj_nonneg h₀ r
    have h1 := Fj_nonneg h₁ r
    have : mixOf lam (q₀, q₁) r = (1 - lam) * q₀ r + lam * q₁ r := rfl
    rw [this]
    exact add_nonneg (by positivity) (by positivity)
  · have : ∑ r, mixOf lam (q₀, q₁) r = ∑ r, ((1 - lam) * q₀ r + lam * q₁ r) := rfl
    rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Fj_sum_one h₀, Fj_sum_one h₁]
    ring
  · have : obs (mixOf lam (q₀, q₁)) a m y
        = ∑ r ∈ obsCell a m y, ((1 - lam) * q₀ r + lam * q₁ r) := rfl
    rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show (∑ r ∈ obsCell a m y, q₀ r) = p a m y from Fj_obs h₀ a m y,
      show (∑ r ∈ obsCell a m y, q₁ r) = p a m y from Fj_obs h₁ a m y]
    ring

/-- `Φ_π(F_sw) = F_joint` for every mixing weight `π ∈ [0,1]`: equation
`eq:imagemax` of the Supplementary Materials.  The set of attainable population
laws is the same under partial-joint and under fully-joint randomization, and does not
depend on `π`. -/
theorem mix_image_Fsw {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mix lam '' Fsw p = Fjoint p :=
  mixOf_image_of_crossing (fun _ hx => Fsw_fst_mem hx) (fun _ hx => Fsw_snd_mem hx)
    (fun _ ha _ hb _ ht => Fjoint_mix_mem ha hb ht)
    (fun _ hq => ⟨Fj_nonneg hq, Fj_nonneg hq, Fj_sum_one hq, Fj_sum_one hq,
      fun m y => Fj_obs hq 𝟘 m y, fun m y => Fj_obs hq 𝟙 m y, fun _ _ _ _ => rfl⟩) hlam

/-- The attainable values of any functional of the population law are the same
under the two randomization assumptions. -/
theorem sw_values_eq (g : (RT → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ Fsw p, g (mix lam qq) = t} = {t | ∃ q ∈ Fjoint p, g q = t} :=
  values_eq_of_mixOf_image (mix_image_Fsw hlam) g

/-! ### Theorem 1, partial-joint tier -/

/-- **Theorem 1 under partial-joint randomization, lower bound.**  For every
allocation ratio `π`, the sharp lower bound on `NDE(a*)` is the Sjölander (2009)
lower bound — the same as under fully-joint randomization. -/
theorem thm1_sw_isLeast (hp : IsObs p) (astar : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Fsw p, nde astar (mix lam qq) = t} (sjLB p astar) := by
  rw [sw_values_eq (nde astar) hlam]
  exact thm1_isLeast hp astar

/-- **Theorem 1 under partial-joint randomization, upper bound.** -/
theorem thm1_sw_isGreatest (hp : IsObs p) (astar : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Fsw p, nde astar (mix lam qq) = t} (sjUB p astar) := by
  rw [sw_values_eq (nde astar) hlam]
  exact thm1_isGreatest hp astar

/-- The bounds under partial-joint randomization do not depend on the allocation
ratio. -/
theorem thm1_sw_indep_of_pi (astar : Bool) {lam lam' : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlam' : lam' ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ Fsw p, nde astar (mix lam qq) = t}
      = {t | ∃ qq ∈ Fsw p, nde astar (mix lam' qq) = t} := by
  rw [sw_values_eq (nde astar) hlam, sw_values_eq (nde astar) hlam']

/-! ### Total randomization -/

/-- The feasible set under total randomization `totR1`: a pair of arm-conditional
response-type laws, each binding its own arm's observed-data equation, tied only
by the arm-invariance of the law of the natural values `{M(a), Y(a)}` — whose cells
are the observed-data cells, equation `eq:totconstraint_I`. -/
def Ftot (p : Bool → Bool → Bool → ℝ) : Set ((RT → ℝ) × (RT → ℝ)) :=
  {qq | (∀ r, 0 ≤ qq.1 r) ∧ (∀ r, 0 ≤ qq.2 r) ∧ (∑ r, qq.1 r = 1) ∧ (∑ r, qq.2 r = 1) ∧
        (∀ m y, obs qq.1 𝟘 m y = p 𝟘 m y) ∧ (∀ m y, obs qq.2 𝟙 m y = p 𝟙 m y) ∧
        (∀ a m y, obs qq.1 a m y = obs qq.2 a m y)}

/-- Partial-joint randomization implies total randomization: the tie of
`eq:totconstraint_I` is the diagonal `a* = a`, `m* = m` of `eq:swconstraint_I`. -/
lemma Fsw_subset_Ftot : Fsw p ⊆ Ftot p := fun _ ⟨h0, h1, h2, h3, h4, h5, h6⟩ =>
  ⟨h0, h1, h2, h3, h4, h5, fun a m y => h6 a m m y⟩

lemma Ftot_fst_mem {qq : (RT → ℝ) × (RT → ℝ)} (h : qq ∈ Ftot p) : qq.1 ∈ Fjoint p := by
  obtain ⟨hn0, _, hs0, _, ho0, ho1, htie⟩ := h
  refine ⟨hn0, hs0, fun a m y => ?_⟩
  cases a
  · exact ho0 m y
  · rw [htie]; exact ho1 m y

lemma Ftot_snd_mem {qq : (RT → ℝ) × (RT → ℝ)} (h : qq ∈ Ftot p) : qq.2 ∈ Fjoint p := by
  obtain ⟨_, hn1, _, hs1, ho0, ho1, htie⟩ := h
  refine ⟨hn1, hs1, fun a m y => ?_⟩
  cases a
  · rw [← htie]; exact ho0 m y
  · exact ho1 m y

/-- `Φ_π(F_tot) = F_joint` for every `π ∈ [0,1]`. -/
theorem mix_image_Ftot {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mix lam '' Ftot p = Fjoint p :=
  mixOf_image_of_crossing (fun _ hx => Ftot_fst_mem hx) (fun _ hx => Ftot_snd_mem hx)
    (fun _ ha _ hb _ ht => Fjoint_mix_mem ha hb ht)
    (fun _ hq => ⟨Fj_nonneg hq, Fj_nonneg hq, Fj_sum_one hq, Fj_sum_one hq,
      fun m y => Fj_obs hq 𝟘 m y, fun m y => Fj_obs hq 𝟙 m y, fun _ _ _ => rfl⟩) hlam

theorem tot_values_eq (g : (RT → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ Ftot p, g (mix lam qq) = t} = {t | ∃ q ∈ Fjoint p, g q = t} :=
  values_eq_of_mixOf_image (mix_image_Ftot hlam) g

/-- **Theorem 1 under total randomization, lower bound.** -/
theorem thm1_tot_isLeast (hp : IsObs p) (astar : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Ftot p, nde astar (mix lam qq) = t} (sjLB p astar) := by
  rw [tot_values_eq (nde astar) hlam]
  exact thm1_isLeast hp astar

/-- **Theorem 1 under total randomization, upper bound.** -/
theorem thm1_tot_isGreatest (hp : IsObs p) (astar : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Ftot p, nde astar (mix lam qq) = t} (sjUB p astar) := by
  rw [tot_values_eq (nde astar) hlam]
  exact thm1_isGreatest hp astar

end SeparableBounds
