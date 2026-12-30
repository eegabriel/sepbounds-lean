import SeparableBounds.Theorem1

/-!
# Result 2: the separable direct effect under the individual-level exclusions

> **Result 2** (`res:I_T4`). Under the NPSEM in `eq:SCM1ex`, extended to settings
> in which `A^M` and `A^Y` are set separately, the sharp bounds for the
> `SDE(a_m)` are identical to those given for the `NDE(a)` in Sjölander (2009)
> under the NPSEM `eq:SCM1`.

This is Setting Ib of the main text, and Section `app:align_IL` of the
Supplementary Materials.  The exposure `A` splits into the two components `A^M`
and `A^Y`, which under determinism are both equal to `A` with probability one.
`XRT` is the response type of the expanded model: `M` may respond to both
components and `Y` to both components and to `M`.

What is proved is a little stronger than the Result: the NPSEM is replaced by
fully-joint randomization (one response-type law shared by the arms, `FjointX`),
consistency, determinism, and the individual-level exclusions `ILsep1`, imposed
as the support condition `Separable` — which is all the NPSEM is used for.
Determinism enters through `xobs`, which reads the observed data off the
diagonal `A^M = A^Y = A`.

The proof is the observation that under `Separable` the separable direct effect
and the natural direct effect have the *same* coefficient vector on response
types — `sdeCoeff_eq_ndeCoeff` — so that `red` and `sec` below identify the two
linear programs.  Theorem 1 then supplies the bounds.  The last section repeats
the argument under partial-joint randomization.

The population-level version, Theorem 2, needs a different proof and is in
`SeparableBounds.Theorem2`.
-/

namespace SeparableBounds

open Finset

/-! ### Response types for the expanded model -/

/-- A response type for the expanded model of Setting Ib. -/
structure XRT where
  /-- `M aM aY` is the counterfactual `M(A^M = aM, A^Y = aY)`. -/
  M : Bool → Bool → Bool
  /-- `Y aY aM m` is the counterfactual `Y(A^Y = aY, A^M = aM, M = m)`. -/
  Y : Bool → Bool → Bool → Bool
  deriving DecidableEq

/-- The equivalence used to transport finiteness onto `XRT`. -/
def xrtEquiv : XRT ≃ ((Bool → Bool → Bool) × (Bool → Bool → Bool → Bool)) where
  toFun R := (R.M, R.Y)
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype XRT := Fintype.ofEquiv _ xrtEquiv.symm

/-- The individual-level exclusions `ILsep1`:
`M(A^Y = a_y, A^M = a_m) = M(a_m)` — no effect of `A^Y` on `M` — and
`Y(A^Y = a_y, A^M = 0, M = m) = Y(A^Y = a_y, A^M = 1, M = m)` — no direct effect
of `A^M` on `Y`.  These are the separability / dismissible-component
assumptions. -/
def Separable (R : XRT) : Prop :=
  (∀ aM aY aY', R.M aM aY = R.M aM aY') ∧ (∀ aY aM aM' m, R.Y aY aM m = R.Y aY aM' m)

/-- Under determinism `A^M = A^Y = A`, so the observed data in arm `a` reads off
the diagonal: `M = M(A^M = a, A^Y = a)` and `Y = Y(A^Y = a, A^M = a, M)`. -/
def xobsCell (a m y : Bool) : Finset XRT :=
  univ.filter fun R => R.M a a = m ∧ R.Y a a m = y

/-- The model-implied `Pr(M = m, Y = y ∣ A = a)` in the expanded model. -/
def xobs (Q : XRT → ℝ) (a m y : Bool) : ℝ := ∑ R ∈ xobsCell a m y, Q R

/-- The coefficient of the separable direct effect
`SDE(a) = Pr{Y(A^Y=1, A^M=a) = 1} - Pr{Y(A^Y=0, A^M=a) = 1}`, where
`Y(A^Y = a_y, A^M = a_m)` is `Y(a_y, a_m, M(a_m, a_y))`. -/
def sdeCoeff (a : Bool) (R : XRT) : ℝ :=
  (if R.Y 𝟙 a (R.M a 𝟙) = 𝟙 then 1 else 0) - (if R.Y 𝟘 a (R.M a 𝟘) = 𝟙 then 1 else 0)

/-- The separable direct effect as a linear functional of the response-type law. -/
def sde (a : Bool) (Q : XRT → ℝ) : ℝ := ∑ R, sdeCoeff a R * Q R

/-- The feasible set for Setting Ib: joint randomization (one law shared by the
two arms), consistency and determinism through `xobs`, and the separability
assumptions through the support condition. -/
def FjointX (p : Bool → Bool → Bool → ℝ) : Set (XRT → ℝ) :=
  {Q | (∀ R, 0 ≤ Q R) ∧ (∑ R, Q R = 1) ∧ (∀ R, ¬ Separable R → Q R = 0) ∧
       ∀ a m y, xobs Q a m y = p a m y}

/-! ### The two models are the same program -/

/-- Reduce an expanded response type to a Setting Ia response type by evaluating
on the diagonal `A^M = A^Y = A`. -/
def red (R : XRT) : RT := ⟨fun a => R.M a a, fun a m => R.Y a a m⟩

/-- Lift a Setting Ia response type to a separable expanded response type. -/
def sec (r : RT) : XRT := ⟨fun aM _ => r.M aM, fun aY _ m => r.Y aY m⟩

@[simp] lemma red_sec (r : RT) : red (sec r) = r := rfl

lemma separable_sec (r : RT) : Separable (sec r) := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma sec_injective : Function.Injective sec := fun r r' h => by
  rw [← red_sec r, ← red_sec r', h]

lemma mem_xobsCell_iff (R : XRT) (a m y : Bool) :
    R ∈ xobsCell a m y ↔ red R ∈ obsCell a m y := by
  simp [xobsCell, obsCell, red]

lemma xobs_eq_sum_ite (Q : XRT → ℝ) (a m y : Bool) :
    xobs Q a m y = ∑ R, (if red R ∈ obsCell a m y then Q R else 0) := by
  rw [eq_comm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext R
  simp [xobsCell, obsCell, red]

lemma obs_eq_sum_ite_sec (q : RT → ℝ) (a m y : Bool) :
    obs q a m y = ∑ r, (if sec r ∈ xobsCell a m y then q r else 0) := by
  rw [eq_comm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext r
  simp [xobsCell, obsCell, sec]

/-- **The key identity.**  Under the separability assumptions the separable direct
effect and the natural direct effect have the same coefficient on every response
type: the two estimands are the same linear functional. -/
lemma sdeCoeff_eq_ndeCoeff {R : XRT} (h : Separable R) (a : Bool) :
    sdeCoeff a R = ndeCoeff a (red R) := by
  obtain ⟨hM, hY⟩ := h
  simp only [sdeCoeff, ndeCoeff, cwCoeff, red]
  rw [hM a 𝟙 a, hM a 𝟘 a, hY 𝟙 a 𝟙 (R.M a a), hY 𝟘 a 𝟘 (R.M a a)]
  rfl

/-! ### Transporting the two programs into each other -/

/-- Push a law on expanded response types forward along `red`. -/
def push (Q : XRT → ℝ) : RT → ℝ := fun r => ∑ R, if red R = r then Q R else 0

/-- Pull a law on Setting Ia response types back along `sec`. -/
def pull (q : RT → ℝ) : XRT → ℝ := fun R => ∑ r, if sec r = R then q r else 0

variable {p : Bool → Bool → Bool → ℝ}

lemma pull_sec (q : RT → ℝ) (r : RT) : pull q (sec r) = q r := by
  simp only [pull, sec_injective.eq_iff]
  simp

lemma pull_eq_zero {R : XRT} (h : ¬ Separable R) (q : RT → ℝ) : pull q R = 0 := by
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [if_neg]
  intro he
  exact h (he ▸ separable_sec r)

lemma push_mem {Q : XRT → ℝ} (hQ : Q ∈ FjointX p) : push Q ∈ Fjoint p := by
  obtain ⟨hn, hs, _, ho⟩ := hQ
  refine ⟨fun r => Finset.sum_nonneg fun R _ => by by_cases h : red R = r <;> simp [h, hn R],
    ?_, fun a m y => ?_⟩
  · rw [show (∑ r, push Q r) = ∑ r : RT, (∑ R, if red R = r then Q R else 0) from rfl,
      sum_push_total]
    exact hs
  · rw [show obs (push Q) a m y = ∑ r ∈ obsCell a m y, (∑ R, if red R = r then Q R else 0)
      from rfl, sum_push_mem_gen]
    rw [← xobs_eq_sum_ite, ho a m y]

lemma nde_push {Q : XRT → ℝ} (hQ : Q ∈ FjointX p) (a : Bool) :
    nde a (push Q) = sde a Q := by
  have h1 : nde a (push Q) = ∑ R, ndeCoeff a (red R) * Q R := by
    rw [show nde a (push Q)
      = ∑ r, ndeCoeff a r * (∑ R, if red R = r then Q R else 0) from rfl]
    exact sum_push_gen red Q (ndeCoeff a)
  rw [h1, sde]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases h : Separable R
  · rw [sdeCoeff_eq_ndeCoeff h]
  · rw [hQ.2.2.1 R h]; ring

lemma pull_mem {q : RT → ℝ} (hq : q ∈ Fjoint p) : pull q ∈ FjointX p := by
  refine ⟨fun R => Finset.sum_nonneg fun r _ => by
      by_cases h : sec r = R <;> simp [h, Fj_nonneg hq r], ?_,
    fun R h => pull_eq_zero h q, fun a m y => ?_⟩
  · rw [show (∑ R, pull q R) = ∑ R : XRT, (∑ r, if sec r = R then q r else 0) from rfl,
      sum_push_total]
    exact Fj_sum_one hq
  · rw [show xobs (pull q) a m y
      = ∑ R ∈ xobsCell a m y, (∑ r, if sec r = R then q r else 0) from rfl,
      sum_push_mem_gen]
    rw [← obs_eq_sum_ite_sec, Fj_obs hq a m y]

lemma sde_pull {q : RT → ℝ} (a : Bool) : sde a (pull q) = nde a q := by
  have h1 : sde a (pull q) = ∑ r, sdeCoeff a (sec r) * q r := by
    rw [show sde a (pull q) = ∑ R, sdeCoeff a R * (∑ r, if sec r = R then q r else 0) from rfl]
    exact sum_push_gen sec q (sdeCoeff a)
  rw [h1, nde]
  exact Finset.sum_congr rfl fun r _ => by
    rw [sdeCoeff_eq_ndeCoeff (separable_sec r), red_sec]

/-- The attainable values of `SDE(a)` in Setting Ib are exactly the attainable
values of `NDE(a)` in Setting Ia. -/
theorem sde_values_eq (a : Bool) :
    {t | ∃ Q ∈ FjointX p, sde a Q = t} = {t | ∃ q ∈ Fjoint p, nde a q = t} := by
  apply Set.eq_of_subset_of_subset
  · rintro t ⟨Q, hQ, rfl⟩
    exact ⟨push Q, push_mem hQ, nde_push hQ a⟩
  · rintro t ⟨q, hq, rfl⟩
    exact ⟨pull q, pull_mem hq, sde_pull a⟩

/-! ### Result 2 -/

/-- **Result 2, lower bound.**  Under fully-joint randomization, consistency,
determinism and the individual-level exclusions `ILsep1`, the sharp lower bound
on `SDE(a)` is the Sjölander (2009) lower bound for `NDE(a)`. -/
theorem res2_isLeast (hp : IsObs p) (a : Bool) :
    IsLeast {t | ∃ Q ∈ FjointX p, sde a Q = t} (sjLB p a) := by
  rw [sde_values_eq]
  exact thm1_isLeast hp a

/-- **Result 2, upper bound.** -/
theorem res2_isGreatest (hp : IsObs p) (a : Bool) :
    IsGreatest {t | ∃ Q ∈ FjointX p, sde a Q = t} (sjUB p a) := by
  rw [sde_values_eq]
  exact thm1_isGreatest hp a


/-! ### Weakening to partial-joint randomization

The mixture argument of `SeparableBounds.Basic` applies verbatim to the expanded
model, so under the individual-level exclusions the separable-effect bounds are
the same under fully-joint and partial-joint randomization.  (Theorem 2 covers
this case too, since `ILsep1` implies `sep1`; the direct proof is kept because
it identifies the programs, not just their extremes.)

The single-world counterfactuals of the expanded model are
`M(A^M = a*, A^Y = a*)` and `Y(A^Y = a*, A^M = a*, M = m*)` — the components are
deterministically equal, so the pair is read off the diagonal, exactly as `xobs`
reads the observed data off it. -/

/-- The cell of the single-world pair of the expanded model. -/
def xswCell (astar mstar m y : Bool) : Finset XRT :=
  univ.filter fun R => R.M astar astar = m ∧ R.Y astar astar mstar = y

/-- The `Q`-mass of a single-world cell of the expanded model. -/
def xswMass (Q : XRT → ℝ) (astar mstar m y : Bool) : ℝ :=
  ∑ R ∈ xswCell astar mstar m y, Q R

lemma xswMass_diag (Q : XRT → ℝ) (a m y : Bool) : xswMass Q a m m y = xobs Q a m y := rfl

/-- The feasible set for Setting Ib under partial-joint randomization `eq:Rsw`. -/
def FswX (p : Bool → Bool → Bool → ℝ) : Set ((XRT → ℝ) × (XRT → ℝ)) :=
  {QQ | (∀ R, 0 ≤ QQ.1 R) ∧ (∀ R, 0 ≤ QQ.2 R) ∧ (∑ R, QQ.1 R = 1) ∧ (∑ R, QQ.2 R = 1) ∧
        (∀ R, ¬ Separable R → QQ.1 R = 0) ∧ (∀ R, ¬ Separable R → QQ.2 R = 0) ∧
        (∀ m y, xobs QQ.1 𝟘 m y = p 𝟘 m y) ∧ (∀ m y, xobs QQ.2 𝟙 m y = p 𝟙 m y) ∧
        (∀ astar mstar m y, xswMass QQ.1 astar mstar m y = xswMass QQ.2 astar mstar m y)}

/-- The population law of the expanded model. -/
def mixX (lam : ℝ) (QQ : (XRT → ℝ) × (XRT → ℝ)) : XRT → ℝ := mixOf lam QQ

lemma FswX_fst_mem {QQ : (XRT → ℝ) × (XRT → ℝ)} (h : QQ ∈ FswX p) : QQ.1 ∈ FjointX p := by
  obtain ⟨hn0, _, hs0, _, hz0, _, ho0, ho1, htie⟩ := h
  refine ⟨hn0, hs0, hz0, fun a m y => ?_⟩
  cases a
  · exact ho0 m y
  · rw [← xswMass_diag, htie, xswMass_diag]; exact ho1 m y

lemma FswX_snd_mem {QQ : (XRT → ℝ) × (XRT → ℝ)} (h : QQ ∈ FswX p) : QQ.2 ∈ FjointX p := by
  obtain ⟨_, hn1, _, hs1, _, hz1, ho0, ho1, htie⟩ := h
  refine ⟨hn1, hs1, hz1, fun a m y => ?_⟩
  cases a
  · rw [← xswMass_diag, ← htie, xswMass_diag]; exact ho0 m y
  · exact ho1 m y

lemma FjointX_mix_mem {Q₀ Q₁ : XRT → ℝ} (h₀ : Q₀ ∈ FjointX p) (h₁ : Q₁ ∈ FjointX p)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : mixOf lam (Q₀, Q₁) ∈ FjointX p := by
  obtain ⟨hl0, hl1⟩ := hlam
  refine ⟨fun R => ?_, ?_, fun R hR => ?_, fun a m y => ?_⟩
  · have e : mixOf lam (Q₀, Q₁) R = (1 - lam) * Q₀ R + lam * Q₁ R := rfl
    have := h₀.1 R; have := h₁.1 R
    rw [e]; exact add_nonneg (by positivity) (by positivity)
  · have e : ∑ R, mixOf lam (Q₀, Q₁) R = ∑ R, ((1 - lam) * Q₀ R + lam * Q₁ R) := rfl
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₀.2.1, h₁.2.1]
    ring
  · have e : mixOf lam (Q₀, Q₁) R = (1 - lam) * Q₀ R + lam * Q₁ R := rfl
    rw [e, h₀.2.2.1 R hR, h₁.2.2.1 R hR]; ring
  · have e : xobs (mixOf lam (Q₀, Q₁)) a m y
        = ∑ R ∈ xobsCell a m y, ((1 - lam) * Q₀ R + lam * Q₁ R) := rfl
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show (∑ R ∈ xobsCell a m y, Q₀ R) = p a m y from h₀.2.2.2 a m y,
      show (∑ R ∈ xobsCell a m y, Q₁ R) = p a m y from h₁.2.2.2 a m y]
    ring

/-- The expanded-model analogue of `mix_image_Fsw`. -/
theorem mixX_image_FswX {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mixX lam '' FswX p = FjointX p :=
  mixOf_image_of_crossing (fun _ hx => FswX_fst_mem hx) (fun _ hx => FswX_snd_mem hx)
    (fun _ ha _ hb _ ht => FjointX_mix_mem ha hb ht)
    (fun _ hQ => ⟨hQ.1, hQ.1, hQ.2.1, hQ.2.1, hQ.2.2.1, hQ.2.2.1,
      fun m y => hQ.2.2.2 𝟘 m y, fun m y => hQ.2.2.2 𝟙 m y, fun _ _ _ _ => rfl⟩) hlam

/-- The attainable values of any functional of the expanded population law are
the same under the two randomization assumptions. -/
theorem swX_values_eq (g : (XRT → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ QQ ∈ FswX p, g (mixX lam QQ) = t} = {t | ∃ Q ∈ FjointX p, g Q = t} :=
  values_eq_of_mixOf_image (mixX_image_FswX hlam) g

/-- **Result 2 under partial-joint randomization, lower bound.** -/
theorem res2_sw_isLeast (hp : IsObs p) (a : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ QQ ∈ FswX p, sde a (mixX lam QQ) = t} (sjLB p a) := by
  rw [swX_values_eq (sde a) hlam]
  exact res2_isLeast hp a

/-- **Result 2 under partial-joint randomization, upper bound.** -/
theorem res2_sw_isGreatest (hp : IsObs p) (a : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ QQ ∈ FswX p, sde a (mixX lam QQ) = t} (sjUB p a) := by
  rw [swX_values_eq (sde a) hlam]
  exact res2_isGreatest hp a

end SeparableBounds
