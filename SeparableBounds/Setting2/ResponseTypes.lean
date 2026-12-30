import SeparableBounds.Basic

/-!
# Setting II: response types, observed data, and the natural direct effects

Setting IIa of the main text: binary exposure `A`, a measured post-treatment
confounder / first mediator `L`, a second mediator `M`, binary outcome `Y`, and
arbitrary unmeasured confounding `U` of `L`, `M` and `Y`.

A subject's response type now records three structural functions,
`R_L : a ↦ L(a)`, `R_M : (a, l) ↦ M(a, l)` and `R_Y : (a, m, l) ↦ Y(a, m, l)`,
so there are `2^2 × 2^4 × 2^8 = 16384` of them, against 64 in Setting I.

The estimand is the natural direct effect for two sequential mediators of
Daniel et al. (2015), equation `eq:NDE2` of the main text,

`NDE(a, a', a'') = Pr{Y(1, L(a), M(a', L(a''))) = 1} - Pr{Y(0, L(a), M(a', L(a''))) = 1}`.

Note that `L` enters twice and the two occurrences carry *separate* indices: `a`
for the copy that `Y` sees and `a''` for the copy that `M` sees.  Off the
diagonal `a = a''` this is a cross-world quantity in `L`, which matters for the
alignment with the separable effects — see `SeparableBounds.Setting2.Separable`.
-/

namespace SeparableBounds
namespace Setting2

open Finset

/-! ## Response types -/

/-- A response type for Setting IIa. -/
structure RT2 where
  /-- `L a` is the counterfactual `L(a)`. -/
  L : Bool → Bool
  /-- `M a l` is the counterfactual `M(a, l)`. -/
  M : Bool → Bool → Bool
  /-- `Y a m l` is the counterfactual `Y(a, m, l)`. -/
  Y : Bool → Bool → Bool → Bool
  deriving DecidableEq

/-- The equivalence used to transport finiteness onto `RT2`. -/
def rt2Equiv :
    RT2 ≃ ((Bool → Bool) × (Bool → Bool → Bool) × (Bool → Bool → Bool → Bool)) where
  toFun r := (r.L, r.M, r.Y)
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype RT2 := Fintype.ofEquiv _ rt2Equiv.symm

@[simp] lemma card_RT2 : Fintype.card RT2 = 16384 := by
  rw [Fintype.card_congr rt2Equiv]; simp

/-! ## Observed data

Under consistency, a subject assigned `A = a` is observed with `L = R_L(a)`,
`M = R_M(a, L)` and `Y = R_Y(a, M, L)`. -/

/-- The observed-data cell: response types that in arm `a` produce `L = l`,
`M = m` and `Y = y`. -/
def obsCell2 (a l m y : Bool) : Finset RT2 :=
  univ.filter fun r => r.L a = l ∧ r.M a l = m ∧ r.Y a m l = y

/-- The model-implied `Pr(L = l, M = m, Y = y ∣ A = a)`. -/
def obs2 (q : RT2 → ℝ) (a l m y : Bool) : ℝ := ∑ r ∈ obsCell2 a l m y, q r

/-- An observed-data distribution for Setting II: nonnegative, summing to one
within each arm.  As in Setting I the observed law is unconstrained. -/
structure IsObs2 (p : Bool → Bool → Bool → Bool → ℝ) : Prop where
  nonneg : ∀ a l m y, 0 ≤ p a l m y
  total : ∀ a, ∑ l, ∑ m, ∑ y, p a l m y = 1

/-- The feasible set under joint randomization: one response-type law shared by
the two arms, compatible with the observed law `p`. -/
def Fjoint2 (p : Bool → Bool → Bool → Bool → ℝ) : Set (RT2 → ℝ) :=
  {q | (∀ r, 0 ≤ q r) ∧ (∑ r, q r = 1) ∧ ∀ a l m y, obs2 q a l m y = p a l m y}

variable {p : Bool → Bool → Bool → Bool → ℝ} {q : RT2 → ℝ}

lemma Fj2_nonneg (hq : q ∈ Fjoint2 p) (r : RT2) : 0 ≤ q r := hq.1 r

lemma Fj2_sum_one (hq : q ∈ Fjoint2 p) : ∑ r, q r = 1 := hq.2.1

lemma Fj2_obs (hq : q ∈ Fjoint2 p) (a l m y : Bool) : obs2 q a l m y = p a l m y :=
  hq.2.2 a l m y

/-! ## The natural direct effects -/

/-- The coefficient of `NDE(a, a', a'')` on the response type `r`, where `a`
indexes the copy of `L` that `Y` sees and `a''` the copy that `M` sees. -/
def ndeCoeff2 (a a' a'' : Bool) (r : RT2) : ℝ :=
  (if r.Y 𝟙 (r.M a' (r.L a'')) (r.L a) = 𝟙 then 1 else 0)
    - (if r.Y 𝟘 (r.M a' (r.L a'')) (r.L a) = 𝟙 then 1 else 0)

/-- `NDE(a, a', a'')` as a linear functional of the response-type law. -/
def nde2 (a a' a'' : Bool) (q : RT2 → ℝ) : ℝ := ∑ r, ndeCoeff2 a a' a'' r * q r


/-! ## Partial-joint randomization

Partial-joint randomization in Setting II ties the arms through the joint law of
the single-world *triple* `{L(a*), M(a*, ℓ*), Y(a*, m*, ℓ*)}`, in place of the
pair `{M(a*), Y(a*, m*)}` of Setting I; this is assumption `eq:Rsw2` of the main
text, and the substitution the Supplementary Materials describes at the end of
Section `app:elim`.  As in Setting I, taking `ℓ* = ℓ` and `m* = m` turns the
triple's cell into an observed-data cell, which is the only property the
crossing step needs. -/

/-- The cell of the single-world triple `{L(a*), M(a*, ℓ*), Y(a*, m*, ℓ*)}`. -/
def swCell2 (astar lstar mstar l m y : Bool) : Finset RT2 :=
  univ.filter fun r => r.L astar = l ∧ r.M astar lstar = m ∧ r.Y astar mstar lstar = y

/-- The `q`-mass of a cell of the single-world triple. -/
def swMass2 (q : RT2 → ℝ) (astar lstar mstar l m y : Bool) : ℝ :=
  ∑ r ∈ swCell2 astar lstar mstar l m y, q r

/-- Taking `ℓ* = ℓ` and `m* = m` turns a single-world cell into an observed-data
cell. -/
lemma swMass2_diag (q : RT2 → ℝ) (a l m y : Bool) : swMass2 q a l m l m y = obs2 q a l m y :=
  rfl

/-- The feasible set under partial-joint randomization `eq:Rsw2` in Setting IIa. -/
def Fsw2 (p : Bool → Bool → Bool → Bool → ℝ) : Set ((RT2 → ℝ) × (RT2 → ℝ)) :=
  {qq | (∀ r, 0 ≤ qq.1 r) ∧ (∀ r, 0 ≤ qq.2 r) ∧ (∑ r, qq.1 r = 1) ∧ (∑ r, qq.2 r = 1) ∧
        (∀ l m y, obs2 qq.1 𝟘 l m y = p 𝟘 l m y) ∧ (∀ l m y, obs2 qq.2 𝟙 l m y = p 𝟙 l m y) ∧
        (∀ astar lstar mstar l m y,
          swMass2 qq.1 astar lstar mstar l m y = swMass2 qq.2 astar lstar mstar l m y)}

/-- The population law: the `π`-mixture of the two arm-conditional laws. -/
def mix2 (lam : ℝ) (qq : (RT2 → ℝ) × (RT2 → ℝ)) : RT2 → ℝ := mixOf lam qq

lemma Fsw2_fst_mem {qq : (RT2 → ℝ) × (RT2 → ℝ)} (h : qq ∈ Fsw2 p) : qq.1 ∈ Fjoint2 p := by
  obtain ⟨hn0, _, hs0, _, ho0, ho1, htie⟩ := h
  refine ⟨hn0, hs0, fun a l m y => ?_⟩
  cases a
  · exact ho0 l m y
  · rw [← swMass2_diag, htie, swMass2_diag]; exact ho1 l m y

lemma Fsw2_snd_mem {qq : (RT2 → ℝ) × (RT2 → ℝ)} (h : qq ∈ Fsw2 p) : qq.2 ∈ Fjoint2 p := by
  obtain ⟨_, hn1, _, hs1, ho0, ho1, htie⟩ := h
  refine ⟨hn1, hs1, fun a l m y => ?_⟩
  cases a
  · rw [← swMass2_diag, ← htie, swMass2_diag]; exact ho0 l m y
  · exact ho1 l m y

lemma Fjoint2_mix_mem {q₀ q₁ : RT2 → ℝ} (h₀ : q₀ ∈ Fjoint2 p) (h₁ : q₁ ∈ Fjoint2 p)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : mixOf lam (q₀, q₁) ∈ Fjoint2 p := by
  obtain ⟨hl0, hl1⟩ := hlam
  refine ⟨fun r => ?_, ?_, fun a l m y => ?_⟩
  · have e : mixOf lam (q₀, q₁) r = (1 - lam) * q₀ r + lam * q₁ r := rfl
    have := Fj2_nonneg h₀ r; have := Fj2_nonneg h₁ r
    rw [e]; exact add_nonneg (by positivity) (by positivity)
  · have e : ∑ r, mixOf lam (q₀, q₁) r = ∑ r, ((1 - lam) * q₀ r + lam * q₁ r) := rfl
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Fj2_sum_one h₀, Fj2_sum_one h₁]
    ring
  · have e : obs2 (mixOf lam (q₀, q₁)) a l m y
        = ∑ r ∈ obsCell2 a l m y, ((1 - lam) * q₀ r + lam * q₁ r) := rfl
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show (∑ r ∈ obsCell2 a l m y, q₀ r) = p a l m y from Fj2_obs h₀ a l m y,
      show (∑ r ∈ obsCell2 a l m y, q₁ r) = p a l m y from Fj2_obs h₁ a l m y]
    ring

/-- The Setting II analogue of `mix_image_Fsw`: the attainable population laws
are the same under partial-joint and under fully-joint randomization, for every `π`. -/
theorem mix2_image_Fsw2 {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mix2 lam '' Fsw2 p = Fjoint2 p :=
  mixOf_image_of_crossing (fun _ hx => Fsw2_fst_mem hx) (fun _ hx => Fsw2_snd_mem hx)
    (fun _ ha _ hb _ ht => Fjoint2_mix_mem ha hb ht)
    (fun _ hq => ⟨Fj2_nonneg hq, Fj2_nonneg hq, Fj2_sum_one hq, Fj2_sum_one hq,
      fun l m y => Fj2_obs hq 𝟘 l m y, fun l m y => Fj2_obs hq 𝟙 l m y,
      fun _ _ _ _ _ _ => rfl⟩) hlam

/-- The attainable values of any functional of the population law are the same
under the two randomization assumptions. -/
theorem sw2_values_eq (g : (RT2 → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ Fsw2 p, g (mix2 lam qq) = t} = {t | ∃ q ∈ Fjoint2 p, g q = t} :=
  values_eq_of_mixOf_image (mix2_image_Fsw2 hlam) g

/-- **The randomization-weakening half of Theorem 3** (`thm:II_T5b`), partial-joint
tier: whatever the sharp bounds on `NDE(a, a', a'')` are under fully-joint
randomization, they are the same under partial-joint randomization `eq:Rsw2`, at
every allocation ratio. -/
theorem nde2_sw_values_eq (a a' a'' : Bool) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ Fsw2 p, nde2 a a' a'' (mix2 lam qq) = t}
      = {t | ∃ q ∈ Fjoint2 p, nde2 a a' a'' q = t} :=
  sw2_values_eq (nde2 a a' a'') hlam

/-! ## Total randomization

Total randomization `totR2` ties only the law of the natural values
`{L(a), M(a), Y(a)}`.  By recursive substitution its cells are the observed-data
cells, so the tie is the diagonal of the partial-joint one and the crossing step
goes through unchanged. -/

/-- The feasible set under total randomization `totR2` in Setting IIa. -/
def Ftot2 (p : Bool → Bool → Bool → Bool → ℝ) : Set ((RT2 → ℝ) × (RT2 → ℝ)) :=
  {qq | (∀ r, 0 ≤ qq.1 r) ∧ (∀ r, 0 ≤ qq.2 r) ∧ (∑ r, qq.1 r = 1) ∧ (∑ r, qq.2 r = 1) ∧
        (∀ l m y, obs2 qq.1 𝟘 l m y = p 𝟘 l m y) ∧ (∀ l m y, obs2 qq.2 𝟙 l m y = p 𝟙 l m y) ∧
        (∀ a l m y, obs2 qq.1 a l m y = obs2 qq.2 a l m y)}

/-- `eq:Rsw2` implies `totR2`. -/
lemma Fsw2_subset_Ftot2 : Fsw2 p ⊆ Ftot2 p := fun _ ⟨h0, h1, h2, h3, h4, h5, h6⟩ =>
  ⟨h0, h1, h2, h3, h4, h5, fun a l m y => h6 a l m l m y⟩

lemma Ftot2_fst_mem {qq : (RT2 → ℝ) × (RT2 → ℝ)} (h : qq ∈ Ftot2 p) : qq.1 ∈ Fjoint2 p := by
  obtain ⟨hn0, _, hs0, _, ho0, ho1, htie⟩ := h
  refine ⟨hn0, hs0, fun a l m y => ?_⟩
  cases a
  · exact ho0 l m y
  · rw [htie]; exact ho1 l m y

lemma Ftot2_snd_mem {qq : (RT2 → ℝ) × (RT2 → ℝ)} (h : qq ∈ Ftot2 p) : qq.2 ∈ Fjoint2 p := by
  obtain ⟨_, hn1, _, hs1, ho0, ho1, htie⟩ := h
  refine ⟨hn1, hs1, fun a l m y => ?_⟩
  cases a
  · rw [← htie]; exact ho0 l m y
  · exact ho1 l m y

theorem mix2_image_Ftot2 {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mix2 lam '' Ftot2 p = Fjoint2 p :=
  mixOf_image_of_crossing (fun _ hx => Ftot2_fst_mem hx) (fun _ hx => Ftot2_snd_mem hx)
    (fun _ ha _ hb _ ht => Fjoint2_mix_mem ha hb ht)
    (fun _ hq => ⟨Fj2_nonneg hq, Fj2_nonneg hq, Fj2_sum_one hq, Fj2_sum_one hq,
      fun l m y => Fj2_obs hq 𝟘 l m y, fun l m y => Fj2_obs hq 𝟙 l m y,
      fun _ _ _ _ => rfl⟩) hlam

/-- **The randomization-weakening half of Theorem 3** (`thm:II_T5b`), total tier. -/
theorem nde2_tot_values_eq (a a' a'' : Bool) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ Ftot2 p, nde2 a a' a'' (mix2 lam qq) = t}
      = {t | ∃ q ∈ Fjoint2 p, nde2 a a' a'' q = t} :=
  values_eq_of_mixOf_image (mix2_image_Ftot2 hlam) (nde2 a a' a'')

end Setting2
end SeparableBounds
