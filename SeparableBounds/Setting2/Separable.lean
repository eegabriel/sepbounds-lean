import SeparableBounds.Setting2.ResponseTypes

/-!
# Setting II: the exclusion restrictions, and the SDE/NDE alignment

Setting IIb of the main text: the exposure `A` splits into three components
`A^L`, `A^M`, `A^Y`, which under determinism all equal `A` with probability one.

`XRT2` is the response type of that expanded model, in which each of `L`, `M`
and `Y` may respond to *all three* components.  `Separable2` is the Setting II
analogue of Setting I's separability assumptions, imposed at the level of the
individual response type: one equality per variable, saying that it responds
only to its own component once its observed parents are held fixed.  These are
the individual-level exclusions `ILsep2` (three lines), one for each arrow missing
from the expanded DAG.  The population-level version, Theorem 4, is in
`SeparableBounds.Setting2.Population`.

The second of the three deserves a word.  `M` must be allowed to depend on `A^L`
*through* `L`, so the exclusion of `A^L` from `M` can only be stated with `L`
held at an intervened value `l` — exactly as Setting I's second assumption holds
`M = m` fixed.  Stating it as `M(A^L = a_l, A^M = a_m) = M(a_m)` would be false.

The main result here is `sde2_values_eq`: the attainable values of
`SDE(a_m, a_l)` in Setting IIb are exactly the attainable values of
`NDE(a_l, a_m, a_l)` in Setting IIa.  So whatever the sharp bounds for the
natural effect on that diagonal turn out to be, they are the sharp bounds for
the separable effect, and conversely.

Note the diagonal.  `sdeCoeff2_eq_ndeCoeff2` forces `a = a'' = a_l`, because the
expanded model has a single `L`, namely `L(A^L = a_l)`, and both `Y` and `M` see
that same copy.  The natural effects `NDE(a, a', a'')` with `a ≠ a''` are
cross-world in `L` and are *not* separable contrasts in this model.
-/

namespace SeparableBounds
namespace Setting2

open Finset

/-! ## Response types for the expanded model -/

/-- A response type for the expanded model of Setting IIb, in which each of `L`,
`M` and `Y` may respond to all three components of the exposure. -/
structure XRT2 where
  /-- `L aL aM aY` is `L(A^L = aL, A^M = aM, A^Y = aY)`. -/
  L : Bool → Bool → Bool → Bool
  /-- `M aM aL aY l` is `M(A^M = aM, A^L = aL, A^Y = aY, L = l)`. -/
  M : Bool → Bool → Bool → Bool → Bool
  /-- `Y aY aM aL m l` is `Y(A^Y = aY, A^M = aM, A^L = aL, M = m, L = l)`. -/
  Y : Bool → Bool → Bool → Bool → Bool → Bool
  deriving DecidableEq

/-- The equivalence used to transport finiteness onto `XRT2`. -/
def xrt2Equiv :
    XRT2 ≃ ((Bool → Bool → Bool → Bool) × (Bool → Bool → Bool → Bool → Bool)
              × (Bool → Bool → Bool → Bool → Bool → Bool)) where
  toFun R := (R.L, R.M, R.Y)
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype XRT2 := Fintype.ofEquiv _ xrt2Equiv.symm

/-- The expanded response-type space is far too large to enumerate — which is
why nothing below computes over it.  Every proof here is structural. -/
lemma card_XRT2 : Fintype.card XRT2 = 2 ^ 56 := by
  rw [Fintype.card_congr xrt2Equiv]
  simp

/-! ## The exclusion restrictions -/

/-- **The Setting II exclusion restrictions**, at the level of an individual
response type.  Each variable responds only to its own component of the exposure,
with its observed parents held fixed:

* `L(A^L = a_l, A^M = a_m, A^Y = a_y) = L(a_l)`;
* `M(A^L = a_l, A^M = a_m, A^Y = a_y, L = l) = M(a_m, l)`;
* `Y(A^L = a_l, A^M = a_m, A^Y = a_y, M = m, L = l) = Y(a_y, m, l)`.

These are the three lines of `ILsep2`, the individual-level strengthening of `sep2` and
`sep2K`. -/
def Separable2 (R : XRT2) : Prop :=
  (∀ aL aM aM' aY aY', R.L aL aM aY = R.L aL aM' aY') ∧
  (∀ aM aL aL' aY aY' l, R.M aM aL aY l = R.M aM aL' aY' l) ∧
  (∀ aY aM aM' aL aL' m l, R.Y aY aM aL m l = R.Y aY aM' aL' m l)

/-! ## Observed data under determinism, and the separable direct effect -/

/-- Under determinism `A^L = A^M = A^Y = A`, so the observed data in arm `a`
reads off the diagonal. -/
def xobsCell2 (a l m y : Bool) : Finset XRT2 :=
  univ.filter fun R => R.L a a a = l ∧ R.M a a a l = m ∧ R.Y a a a m l = y

/-- The model-implied `Pr(L = l, M = m, Y = y ∣ A = a)` in the expanded model. -/
def xobs2 (Q : XRT2 → ℝ) (a l m y : Bool) : ℝ := ∑ R ∈ xobsCell2 a l m y, Q R

/-- `Y(A^Y = aY, A^M = aM, A^L = aL)` as a function of the response type: the
component assignment propagates through `L` and then `M`. -/
def xY (R : XRT2) (aY aM aL : Bool) : Bool :=
  R.Y aY aM aL (R.M aM aL aY (R.L aL aM aY)) (R.L aL aM aY)

/-- The coefficient of `SDE(a_m, a_l)` of equation `eq:SDE2` of the main text,
`Pr{Y(A^Y=1, A^M=a_m, A^L=a_l) = 1} - Pr{Y(A^Y=0, A^M=a_m, A^L=a_l) = 1}`. -/
def sdeCoeff2 (am al : Bool) (R : XRT2) : ℝ :=
  (if xY R 𝟙 am al = 𝟙 then 1 else 0) - (if xY R 𝟘 am al = 𝟙 then 1 else 0)

/-- `SDE(a_m, a_l)` as a linear functional of the response-type law. -/
def sde2 (am al : Bool) (Q : XRT2 → ℝ) : ℝ := ∑ R, sdeCoeff2 am al R * Q R

/-- The feasible set for Setting IIb: joint randomization, consistency and
determinism through `xobs2`, and the exclusion restrictions through the support
condition. -/
def FjointX2 (p : Bool → Bool → Bool → Bool → ℝ) : Set (XRT2 → ℝ) :=
  {Q | (∀ R, 0 ≤ Q R) ∧ (∑ R, Q R = 1) ∧ (∀ R, ¬ Separable2 R → Q R = 0) ∧
       ∀ a l m y, xobs2 Q a l m y = p a l m y}

/-! ## The two models are the same program -/

/-- Reduce an expanded response type by evaluating on the diagonal
`A^L = A^M = A^Y = A`. -/
def red2 (R : XRT2) : RT2 :=
  ⟨fun a => R.L a a a, fun a l => R.M a a a l, fun a m l => R.Y a a a m l⟩

/-- Lift a Setting IIa response type to a separable expanded one. -/
def sec2 (r : RT2) : XRT2 :=
  ⟨fun aL _ _ => r.L aL, fun aM _ _ l => r.M aM l, fun aY _ _ m l => r.Y aY m l⟩

@[simp] lemma red2_sec2 (r : RT2) : red2 (sec2 r) = r := rfl

lemma separable2_sec2 (r : RT2) : Separable2 (sec2 r) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

lemma sec2_injective : Function.Injective sec2 := fun r r' h => by
  rw [← red2_sec2 r, ← red2_sec2 r', h]

lemma mem_xobsCell2_iff (R : XRT2) (a l m y : Bool) :
    R ∈ xobsCell2 a l m y ↔ red2 R ∈ obsCell2 a l m y := by
  simp [xobsCell2, obsCell2, red2]

lemma xobs2_eq_sum_ite (Q : XRT2 → ℝ) (a l m y : Bool) :
    xobs2 Q a l m y = ∑ R, (if red2 R ∈ obsCell2 a l m y then Q R else 0) := by
  rw [eq_comm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext R
  simp [xobsCell2, obsCell2, red2]

lemma obs2_eq_sum_ite_sec2 (q : RT2 → ℝ) (a l m y : Bool) :
    obs2 q a l m y = ∑ r, (if sec2 r ∈ xobsCell2 a l m y then q r else 0) := by
  rw [eq_comm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext r
  simp [xobsCell2, obsCell2, sec2]

/-- Under the exclusion restrictions the expanded counterfactual
`Y(A^Y = a_y, A^M = a_m, A^L = a_l)` collapses onto the single `L` of the reduced
model: there is only one copy of `L`, namely `L(a_l)`, and both `M` and `Y` see
it. -/
lemma xY_eq_of_separable {R : XRT2} (h : Separable2 R) (aY am al : Bool) :
    xY R aY am al
      = (red2 R).Y aY ((red2 R).M am ((red2 R).L al)) ((red2 R).L al) := by
  obtain ⟨hL, hM, hY⟩ := h
  simp only [xY, red2]
  rw [hL al am al aY al, hM am al am aY am, hY aY am aY al aY]

/-- **The key identity.**  Under the exclusion restrictions `SDE(a_m, a_l)` and
`NDE(a_l, a_m, a_l)` have the same coefficient on every response type: the two
estimands are the same linear functional.  The natural effect is pinned to the
diagonal `a = a'' = a_l`.  This is the comparison of `eq:sde2coeff` with `eq:nde2coeff` that
proves Result 5 in the supplement, for every `(a_m, a_l)`. -/
lemma sdeCoeff2_eq_ndeCoeff2 {R : XRT2} (h : Separable2 R) (am al : Bool) :
    sdeCoeff2 am al R = ndeCoeff2 al am al (red2 R) := by
  simp only [sdeCoeff2, ndeCoeff2, xY_eq_of_separable h]

/-! ## Transporting the two programs into each other -/

/-- Push a law on expanded response types forward along `red2`. -/
def push2 (Q : XRT2 → ℝ) : RT2 → ℝ := fun r => ∑ R, if red2 R = r then Q R else 0

/-- Pull a law on Setting IIa response types back along `sec2`. -/
def pull2 (q : RT2 → ℝ) : XRT2 → ℝ := fun R => ∑ r, if sec2 r = R then q r else 0

variable {p : Bool → Bool → Bool → Bool → ℝ}

lemma pull2_eq_zero {R : XRT2} (h : ¬ Separable2 R) (q : RT2 → ℝ) : pull2 q R = 0 := by
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [if_neg]
  intro he
  exact h (he ▸ separable2_sec2 r)

lemma push2_mem {Q : XRT2 → ℝ} (hQ : Q ∈ FjointX2 p) : push2 Q ∈ Fjoint2 p := by
  obtain ⟨hn, hs, _, ho⟩ := hQ
  refine ⟨fun r => Finset.sum_nonneg fun R _ => by
      by_cases h : red2 R = r <;> simp [h, hn R], ?_, fun a l m y => ?_⟩
  · rw [show (∑ r, push2 Q r) = ∑ r : RT2, (∑ R, if red2 R = r then Q R else 0) from rfl,
      sum_push_total]
    exact hs
  · rw [show obs2 (push2 Q) a l m y
      = ∑ r ∈ obsCell2 a l m y, (∑ R, if red2 R = r then Q R else 0) from rfl,
      sum_push_mem_gen, ← xobs2_eq_sum_ite, ho a l m y]

lemma nde2_push2 {Q : XRT2 → ℝ} (hQ : Q ∈ FjointX2 p) (am al : Bool) :
    nde2 al am al (push2 Q) = sde2 am al Q := by
  have h1 : nde2 al am al (push2 Q) = ∑ R, ndeCoeff2 al am al (red2 R) * Q R := by
    rw [show nde2 al am al (push2 Q)
      = ∑ r, ndeCoeff2 al am al r * (∑ R, if red2 R = r then Q R else 0) from rfl]
    exact sum_push_gen red2 Q (ndeCoeff2 al am al)
  rw [h1, sde2]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases h : Separable2 R
  · rw [sdeCoeff2_eq_ndeCoeff2 h]
  · rw [hQ.2.2.1 R h]; ring

lemma pull2_mem {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) : pull2 q ∈ FjointX2 p := by
  refine ⟨fun R => Finset.sum_nonneg fun r _ => by
      by_cases h : sec2 r = R <;> simp [h, Fj2_nonneg hq r], ?_,
    fun R h => pull2_eq_zero h q, fun a l m y => ?_⟩
  · rw [show (∑ R, pull2 q R) = ∑ R : XRT2, (∑ r, if sec2 r = R then q r else 0) from rfl,
      sum_push_total]
    exact Fj2_sum_one hq
  · rw [show xobs2 (pull2 q) a l m y
      = ∑ R ∈ xobsCell2 a l m y, (∑ r, if sec2 r = R then q r else 0) from rfl,
      sum_push_mem_gen, ← obs2_eq_sum_ite_sec2, Fj2_obs hq a l m y]

lemma sde2_pull2 {q : RT2 → ℝ} (am al : Bool) : sde2 am al (pull2 q) = nde2 al am al q := by
  have h1 : sde2 am al (pull2 q) = ∑ r, sdeCoeff2 am al (sec2 r) * q r := by
    rw [show sde2 am al (pull2 q)
      = ∑ R, sdeCoeff2 am al R * (∑ r, if sec2 r = R then q r else 0) from rfl]
    exact sum_push_gen sec2 q (sdeCoeff2 am al)
  rw [h1, nde2]
  exact Finset.sum_congr rfl fun r _ => by
    rw [sdeCoeff2_eq_ndeCoeff2 (separable2_sec2 r), red2_sec2]

/-- **Result 5** (`res:II_T4`).  Under fully-joint randomization,
consistency, determinism and the exclusion restrictions, the attainable values of
`SDE(a_m, a_l)` in the expanded model of Setting IIb are exactly the attainable
values of `NDE(a_l, a_m, a_l)` in Setting IIa.  Hence the two estimands have the
same sharp bounds, whatever those bounds are. -/
theorem sde2_values_eq (am al : Bool) :
    {t | ∃ Q ∈ FjointX2 p, sde2 am al Q = t}
      = {t | ∃ q ∈ Fjoint2 p, nde2 al am al q = t} := by
  apply Set.eq_of_subset_of_subset
  · rintro t ⟨Q, hQ, rfl⟩
    exact ⟨push2 Q, push2_mem hQ, nde2_push2 hQ am al⟩
  · rintro t ⟨q, hq, rfl⟩
    exact ⟨pull2 q, pull2_mem hq, sde2_pull2 am al⟩

/-- Consequence: the sharp bounds transfer in both directions, for any candidate
bound.  `SeparableBounds.Setting2.Theorem3` supplies the Gabriel et al.
expressions for `NDE(a_l, a_m, a_l)`, and this turns them into the sharp bounds for
`SDE(a_m, a_l)`. -/
theorem sde2_isLeast_iff (am al : Bool) (b : ℝ) :
    IsLeast {t | ∃ Q ∈ FjointX2 p, sde2 am al Q = t} b
      ↔ IsLeast {t | ∃ q ∈ Fjoint2 p, nde2 al am al q = t} b := by
  rw [sde2_values_eq]

theorem sde2_isGreatest_iff (am al : Bool) (b : ℝ) :
    IsGreatest {t | ∃ Q ∈ FjointX2 p, sde2 am al Q = t} b
      ↔ IsGreatest {t | ∃ q ∈ Fjoint2 p, nde2 al am al q = t} b := by
  rw [sde2_values_eq]


/-! ## Weakening to partial-joint randomization

As in Setting I, determinism means the single-world triple of the
expanded model is read off the diagonal `A^L = A^M = A^Y = a*`. -/

/-- The cell of the single-world triple of the expanded model. -/
def xswCell2 (astar lstar mstar l m y : Bool) : Finset XRT2 :=
  univ.filter fun R => R.L astar astar astar = l ∧ R.M astar astar astar lstar = m
    ∧ R.Y astar astar astar mstar lstar = y

/-- The `Q`-mass of a single-world cell of the expanded model. -/
def xswMass2 (Q : XRT2 → ℝ) (astar lstar mstar l m y : Bool) : ℝ :=
  ∑ R ∈ xswCell2 astar lstar mstar l m y, Q R

lemma xswMass2_diag (Q : XRT2 → ℝ) (a l m y : Bool) :
    xswMass2 Q a l m l m y = xobs2 Q a l m y := rfl

/-- The feasible set for Setting IIb under partial-joint randomization. -/
def FswX2 (p : Bool → Bool → Bool → Bool → ℝ) : Set ((XRT2 → ℝ) × (XRT2 → ℝ)) :=
  {QQ | (∀ R, 0 ≤ QQ.1 R) ∧ (∀ R, 0 ≤ QQ.2 R) ∧ (∑ R, QQ.1 R = 1) ∧ (∑ R, QQ.2 R = 1) ∧
        (∀ R, ¬ Separable2 R → QQ.1 R = 0) ∧ (∀ R, ¬ Separable2 R → QQ.2 R = 0) ∧
        (∀ l m y, xobs2 QQ.1 𝟘 l m y = p 𝟘 l m y) ∧
        (∀ l m y, xobs2 QQ.2 𝟙 l m y = p 𝟙 l m y) ∧
        (∀ astar lstar mstar l m y,
          xswMass2 QQ.1 astar lstar mstar l m y = xswMass2 QQ.2 astar lstar mstar l m y)}

/-- The population law of the expanded model. -/
def mixX2 (lam : ℝ) (QQ : (XRT2 → ℝ) × (XRT2 → ℝ)) : XRT2 → ℝ := mixOf lam QQ

lemma FswX2_fst_mem {QQ : (XRT2 → ℝ) × (XRT2 → ℝ)} (h : QQ ∈ FswX2 p) :
    QQ.1 ∈ FjointX2 p := by
  obtain ⟨hn0, _, hs0, _, hz0, _, ho0, ho1, htie⟩ := h
  refine ⟨hn0, hs0, hz0, fun a l m y => ?_⟩
  cases a
  · exact ho0 l m y
  · rw [← xswMass2_diag, htie, xswMass2_diag]; exact ho1 l m y

lemma FswX2_snd_mem {QQ : (XRT2 → ℝ) × (XRT2 → ℝ)} (h : QQ ∈ FswX2 p) :
    QQ.2 ∈ FjointX2 p := by
  obtain ⟨_, hn1, _, hs1, _, hz1, ho0, ho1, htie⟩ := h
  refine ⟨hn1, hs1, hz1, fun a l m y => ?_⟩
  cases a
  · rw [← xswMass2_diag, ← htie, xswMass2_diag]; exact ho0 l m y
  · exact ho1 l m y

lemma FjointX2_mix_mem {Q₀ Q₁ : XRT2 → ℝ} (h₀ : Q₀ ∈ FjointX2 p) (h₁ : Q₁ ∈ FjointX2 p)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : mixOf lam (Q₀, Q₁) ∈ FjointX2 p := by
  obtain ⟨hl0, hl1⟩ := hlam
  refine ⟨fun R => ?_, ?_, fun R hR => ?_, fun a l m y => ?_⟩
  · have e : mixOf lam (Q₀, Q₁) R = (1 - lam) * Q₀ R + lam * Q₁ R := rfl
    have := h₀.1 R; have := h₁.1 R
    rw [e]; exact add_nonneg (by positivity) (by positivity)
  · have e : ∑ R, mixOf lam (Q₀, Q₁) R = ∑ R, ((1 - lam) * Q₀ R + lam * Q₁ R) := rfl
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₀.2.1, h₁.2.1]
    ring
  · have e : mixOf lam (Q₀, Q₁) R = (1 - lam) * Q₀ R + lam * Q₁ R := rfl
    rw [e, h₀.2.2.1 R hR, h₁.2.2.1 R hR]; ring
  · have e : xobs2 (mixOf lam (Q₀, Q₁)) a l m y
        = ∑ R ∈ xobsCell2 a l m y, ((1 - lam) * Q₀ R + lam * Q₁ R) := rfl
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show (∑ R ∈ xobsCell2 a l m y, Q₀ R) = p a l m y from h₀.2.2.2 a l m y,
      show (∑ R ∈ xobsCell2 a l m y, Q₁ R) = p a l m y from h₁.2.2.2 a l m y]
    ring

theorem mixX2_image_FswX2 {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mixX2 lam '' FswX2 p = FjointX2 p :=
  mixOf_image_of_crossing (fun _ hx => FswX2_fst_mem hx) (fun _ hx => FswX2_snd_mem hx)
    (fun _ ha _ hb _ ht => FjointX2_mix_mem ha hb ht)
    (fun _ hQ => ⟨hQ.1, hQ.1, hQ.2.1, hQ.2.1, hQ.2.2.1, hQ.2.2.1,
      fun l m y => hQ.2.2.2 𝟘 l m y, fun l m y => hQ.2.2.2 𝟙 l m y,
      fun _ _ _ _ _ _ => rfl⟩) hlam

theorem swX2_values_eq (g : (XRT2 → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ QQ ∈ FswX2 p, g (mixX2 lam QQ) = t} = {t | ∃ Q ∈ FjointX2 p, g Q = t} :=
  values_eq_of_mixOf_image (mixX2_image_FswX2 hlam) g

/-- **Result 5 under partial-joint randomization**, as far as it can be stated
without the Gabriel et al. expressions: under consistency, determinism, the
individual-level exclusions and *either* fully-joint or partial-joint
randomization, the attainable
values of `SDE(a_m, a_l)` are exactly the attainable values of
`NDE(a_l, a_m, a_l)` under joint randomization.  Hence the two estimands have the
same sharp bounds, under either randomization assumption and at every allocation
ratio. -/
theorem sde2_sw_values_eq (am al : Bool) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ QQ ∈ FswX2 p, sde2 am al (mixX2 lam QQ) = t}
      = {t | ∃ q ∈ Fjoint2 p, nde2 al am al q = t} := by
  rw [swX2_values_eq (sde2 am al) hlam, sde2_values_eq]

end Setting2
end SeparableBounds
