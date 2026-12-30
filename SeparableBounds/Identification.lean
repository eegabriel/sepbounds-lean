import SeparableBounds.Theorem2
import SeparableBounds.Result1

/-!
# Point identification in Setting I, and the claims of Section 3.1 about `eq:CWI`

**Remark 1.**  Under cross-world independence `eq:CWI` and consistency,
`NDE(a)` is identified by
`∑_m {Pr(Y = 1 ∣ A = 1, M = m) - Pr(Y = 1 ∣ A = 0, M = m)} Pr(M = m ∣ A = a)`
(`idNDE`), under fully-joint, partial-joint (`eq:Rsw`) or total randomization
(`totR1`).  In the response-type model the argument is the one the remark gives
for `totR1`: the observed cell `(M = m, Y = 1)` in arm `a` is
`Pr{M(a) = m, Y(a, m) = 1}`, and single-world independence, the `a = a'` instance
of `eq:CWI`, turns it into `Pr{Y(a, m) = 1} Pr(M = m ∣ A = a)`
(`probY_eq_cLo`).  The two-arm tiers reduce to the fully-joint one because the
`π`-mixture of a feasible pair is a fully-joint law.

**The identification of `SDE(a_m)` and Remark 2.**  Under determinism, `sep1`
and `eq:SWIsep`, `SDE(a_m)` has the same identifying functional
(`sde_identified`), at every randomization tier.  `eq:SWIsep` with `a^M ≠ a^Y`
factors each term, `sep1` moves both factors to the diagonal, and `eq:SWIsep`
with `a^M = a^Y` identifies the outcome factor.

**Section 3.1.**
* Determinism, `ILsep1` and `eq:SWIsep` imply `eq:CWI` (`cwi_of_ILsep1`).
* `sep1`, `eq:SWIsep` and determinism do not (`Qb`, `not_cwi_Qb`).
* The `U ~ Bernoulli(1/2)` example: `sep1` holds, `ILsep1` and `eq:SWIsep` fail,
  `SDE(a) = -1/2` and `NDE(a) = 0` (`Qc`).
* Under `sep1` and `eq:SWIsep`, if `A^Y` has no direct effect on `Y` in
  distribution, `Pr{Y(1, m) = 1} = Pr{Y(0, m) = 1}` for each `m`, then
  `SDE(a) = 0` (`sde_zero_of_no_direct`).
* The manuscript says that `SDE(a_m) ≠ 0` with `NDE(a) = 0` cannot occur under
  `ILsep1` together with `eq:SWIsep`.  This holds, and already under `ILsep1`
  alone, because there `SDE(a) = NDE(a)` (`nde_push`).
* `ILsep1` cannot be weakened to `sep1` in that sentence: under `sep1`,
  `eq:SWIsep` and determinism the law `Qb` has `SDE(0) = -1/4` and `NDE(0) = 0`
  (`sde_ne_nde_Qb`).
-/

namespace SeparableBounds

open Finset

variable {p : Bool → Bool → Bool → ℝ}

/-! ## Point masses -/

section PointMass

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- The law putting mass `w i` on `f i`. -/
def pointMass (f : ι → α) (w : ι → ℝ) : α → ℝ := fun x => ∑ i, if f i = x then w i else 0

lemma prob_pointMass (f : ι → α) (w : ι → ℝ) (P : α → Prop) [DecidablePred P] :
    prob (pointMass f w) P = ∑ i, if P (f i) then w i else 0 := by
  rw [prob_eq_sum_filter]
  exact (sum_push_mem_gen _ f w).trans (by simp [mem_filter])

omit [Fintype α] in
lemma pointMass_nonneg {f : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : α) :
    0 ≤ pointMass f w x :=
  sum_nonneg fun i _ => by split_ifs; exacts [hw i, le_refl 0]

lemma sum_pointMass (f : ι → α) (w : ι → ℝ) : ∑ x, pointMass f w x = ∑ i, w i :=
  sum_push_total f w

end PointMass

/-! ## The independence assumptions -/

/-- **Cross-world independence `eq:CWI`**: `Y(a, m) ⫫ M(a')` for all `a, a', m`. -/
def CWI (q : RT → ℝ) : Prop :=
  ∀ a a' m m' y, prob q (fun r => r.M a' = m' ∧ r.Y a m = y)
    = prob q (fun r => r.M a' = m') * prob q (fun r => r.Y a m = y)

lemma CWI.swi {q : RT → ℝ} (h : CWI q) : SWI q := fun a m m' y => h a a m m' y

/-- **`eq:SWIsep`**: `Y(a^M, a^Y, m) ⫫ M(a^M, a^Y)` for all `a^M, a^Y, m`.  (In
`XRT` the outcome is indexed `Y a^Y a^M m`.) -/
def SWIsep (Q : XRT → ℝ) : Prop :=
  ∀ aM aY m m' y, prob Q (fun R => R.M aM aY = m' ∧ R.Y aY aM m = y)
    = prob Q (fun R => R.M aM aY = m') * prob Q (fun R => R.Y aY aM m = y)

/-! ## The identifying functional -/

/-- `∑_m Pr(Y = 1 ∣ A = a_y, M = m) Pr(M = m ∣ A = a_m)`. -/
noncomputable def idT (p : Bool → Bool → Bool → ℝ) (aY aM : Bool) : ℝ :=
  ∑ m, cLo p aY m * pM p aM m

/-- The identifying functional of `NDE(a)` and `SDE(a)`. -/
noncomputable def idNDE (p : Bool → Bool → Bool → ℝ) (a : Bool) : ℝ :=
  ∑ m, (cLo p 𝟙 m - cLo p 𝟘 m) * pM p a m

lemma idNDE_eq (a : Bool) : idNDE p a = idT p 𝟙 a - idT p 𝟘 a := by
  simp only [idNDE, idT, sub_mul, sum_sub_distrib]

/-! ## Remark 1: `NDE(a)` -/

/-- Single-world independence identifies the controlled outcome. -/
lemma probY_eq_cLo {q : RT → ℝ} (hq : q ∈ Fjoint p) (hs : SWI q) {a m : Bool}
    (hpos : 0 < pM p a m) : prob q (fun r => r.Y a m = 𝟙) = cLo p a m := by
  have hθ : p a m 𝟙 = pM p a m * prob q (fun r => r.Y a m = 𝟙) := by
    rw [← Fj_obs hq a m 𝟙, obs_eq_prob, hs a m m 𝟙, probM_eq hq]
  rw [cLo, hθ, mul_div_cancel_left₀ _ hpos.ne']

/-- **`Pr{Y(a_y, M(a_m)) = 1}` is identified under `eq:CWI`.** -/
theorem cw_identified {q : RT → ℝ} (hq : q ∈ Fjoint p) (hc : CWI q)
    (hpos : ∀ a m, 0 < pM p a m) (aY aM : Bool) : cw aY aM q = idT p aY aM := by
  rw [cw_eq_prob, prob_split (fun r => r.M aM), idT]
  refine sum_congr rfl fun m _ => ?_
  rw [show prob q (fun r => r.Y aY (r.M aM) = 𝟙 ∧ r.M aM = m)
      = prob q (fun r => r.M aM = m ∧ r.Y aY m = 𝟙) from prob_congr fun r _ => by
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
        · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩,
    hc aY aM m m 𝟙, probM_eq hq, probY_eq_cLo hq hc.swi (hpos aY m), mul_comm]

/-- **Remark 1, fully-joint randomization.** -/
theorem nde_identified {q : RT → ℝ} (hq : q ∈ Fjoint p) (hc : CWI q)
    (hpos : ∀ a m, 0 < pM p a m) (a : Bool) : nde a q = idNDE p a := by
  rw [nde_eq_cw_sub, cw_identified hq hc hpos, cw_identified hq hc hpos, idNDE_eq]

/-- **Remark 1, total randomization `totR1`**, with `eq:CWI` on the population
law. -/
theorem nde_identified_tot {qq : (RT → ℝ) × (RT → ℝ)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hqq : qq ∈ Ftot p) (hc : CWI (mix lam qq))
    (hpos : ∀ a m, 0 < pM p a m) (a : Bool) : nde a (mix lam qq) = idNDE p a := by
  have hm : mix lam qq ∈ Fjoint p := by rw [← mix_image_Ftot hlam]; exact ⟨qq, hqq, rfl⟩
  exact nde_identified hm hc hpos a

/-- **Remark 1, partial-joint randomization `eq:Rsw`.** -/
theorem nde_identified_sw {qq : (RT → ℝ) × (RT → ℝ)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hqq : qq ∈ Fsw p) (hc : CWI (mix lam qq))
    (hpos : ∀ a m, 0 < pM p a m) (a : Bool) : nde a (mix lam qq) = idNDE p a := by
  have hm : mix lam qq ∈ Fjoint p := by rw [← mix_image_Fsw hlam]; exact ⟨qq, hqq, rfl⟩
  exact nde_identified hm hc hpos a

/-! ## `SDE(a_m)` and Remark 2 -/

/-- Under `sep1` and `eq:SWIsep` each term of `SDE` factors into diagonal
marginals, with no observed data involved. -/
lemma xcw_factor {Q : XRT → ℝ} (hS : SepPop Q) (hs : SWIsep Q) (aY aM : Bool) :
    xcw aY aM Q = ∑ m, prob Q (fun R => R.M aM aM = m) * prob Q (fun R => R.Y aY aY m = 𝟙) := by
  rw [xcw, prob_split (fun R => R.M aM aY)]
  refine sum_congr rfl fun m _ => ?_
  rw [show prob Q (fun R => R.Y aY aM (R.M aM aY) = 𝟙 ∧ R.M aM aY = m)
      = prob Q (fun R => R.M aM aY = m ∧ R.Y aY aM m = 𝟙) from prob_congr fun R _ => by
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
        · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩,
    hs aM aY m m 𝟙, hS.1 aM aY m, hS.2 aY aM m 𝟙]

/-- `eq:SWIsep` on the diagonal identifies the controlled outcome. -/
lemma probYdiag_eq_cLo {Q : XRT → ℝ} (hQ : Q ∈ FobsX p) (hs : SWIsep Q) {a m : Bool}
    (hpos : 0 < pM p a m) : prob Q (fun R => R.Y a a m = 𝟙) = cLo p a m := by
  have hθ : p a m 𝟙 = pM p a m * prob Q (fun R => R.Y a a m = 𝟙) := by
    rw [← hQ.2.2 a m 𝟙, xobs_eq_prob, hs a a m m 𝟙, probM_diag hQ]
  rw [cLo, hθ, mul_div_cancel_left₀ _ hpos.ne']

/-- **`Pr{Y(A^M = a_m, A^Y = a_y) = 1}` is identified** under determinism,
`sep1` and `eq:SWIsep`. -/
theorem xcw_identified {Q : XRT → ℝ} (hQ : Q ∈ FpopX p) (hs : SWIsep Q)
    (hpos : ∀ a m, 0 < pM p a m) (aY aM : Bool) : xcw aY aM Q = idT p aY aM := by
  rw [xcw_factor hQ.2 hs, idT]
  refine sum_congr rfl fun m _ => ?_
  rw [probM_diag hQ.1, probYdiag_eq_cLo hQ.1 hs (hpos aY m), mul_comm]

/-- **`SDE(a_m)` is identified, with the functional of `NDE(a)`**, under
determinism, `sep1` and `eq:SWIsep`, fully-joint randomization. -/
theorem sde_identified {Q : XRT → ℝ} (hQ : Q ∈ FpopX p) (hs : SWIsep Q)
    (hpos : ∀ a m, 0 < pM p a m) (a : Bool) : sde a Q = idNDE p a := by
  rw [sde_eq_xcw, xcw_identified hQ hs hpos, xcw_identified hQ hs hpos, idNDE_eq]

/-- The same under `ILsep1`. -/
theorem sde_identified_IL {Q : XRT → ℝ} (hQ : Q ∈ FjointX p) (hs : SWIsep Q)
    (hpos : ∀ a m, 0 < pM p a m) (a : Bool) : sde a Q = idNDE p a :=
  sde_identified (FjointX_subset_FpopX hQ) hs hpos a

/-- **Remark 2: `SDE(a_m)` under total randomization `totR1`.** -/
theorem sde_identified_tot {QQ : (XRT → ℝ) × (XRT → ℝ)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hQQ : QQ ∈ FtotPopX p lam) (hs : SWIsep (mixX lam QQ))
    (hpos : ∀ a m, 0 < pM p a m) (a : Bool) : sde a (mixX lam QQ) = idNDE p a := by
  have hm : mixX lam QQ ∈ FpopX p := by rw [← mixX_image_FtotPopX hlam]; exact ⟨QQ, hQQ, rfl⟩
  exact sde_identified hm hs hpos a

/-- **`SDE(a_m)` under partial-joint randomization `eq:Rsw`.** -/
theorem sde_identified_sw {QQ : (XRT → ℝ) × (XRT → ℝ)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hQQ : QQ ∈ FswPopX p lam) (hs : SWIsep (mixX lam QQ))
    (hpos : ∀ a m, 0 < pM p a m) (a : Bool) : sde a (mixX lam QQ) = idNDE p a := by
  have hm : mixX lam QQ ∈ FpopX p := by rw [← mixX_image_FswPopX hlam]; exact ⟨QQ, hQQ, rfl⟩
  exact sde_identified hm hs hpos a

/-! ## Section 3.1: when `eq:SWIsep` gives `eq:CWI` -/

/-- Event probabilities under the reduction to the diagonal. -/
lemma prob_push (Q : XRT → ℝ) (P : RT → Prop) [DecidablePred P] :
    prob (push Q) P = prob Q (fun R => P (red R)) := by
  rw [prob_eq_sum_filter, prob_eq_sum_filter,
    show (∑ r ∈ univ.filter P, push Q r)
      = ∑ r ∈ univ.filter P, ∑ R, if red R = r then Q R else 0 from rfl,
    sum_push_mem_gen, sum_filter]
  simp [mem_filter]

/-- **Determinism, `ILsep1` and `eq:SWIsep` imply `eq:CWI`** for the original
counterfactuals `M(a) = M(a, a)`, `Y(a, m) = Y(a, a, m)`. -/
theorem cwi_of_ILsep1 {Q : XRT → ℝ} (hQ : Q ∈ FjointX p) (hs : SWIsep Q) : CWI (push Q) := by
  obtain ⟨_, _, hz, _⟩ := hQ
  have hS : ∀ R, Q R ≠ 0 → Separable R := fun R hR => by by_contra hc; exact hR (hz R hc)
  intro a a' m m' y
  simp only [prob_push]
  have e1 : prob Q (fun R => (red R).M a' = m' ∧ (red R).Y a m = y)
      = prob Q (fun R => R.M a' a = m' ∧ R.Y a a' m = y) := prob_congr fun R hR => by
    show R.M a' a' = m' ∧ R.Y a a m = y ↔ _
    rw [(hS R hR).1 a' a' a, (hS R hR).2 a a a' m]
  have e2 : prob Q (fun R => (red R).M a' = m') = prob Q (fun R => R.M a' a = m') :=
    prob_congr fun R hR => by
      show R.M a' a' = m' ↔ _
      rw [(hS R hR).1 a' a' a]
  have e3 : prob Q (fun R => (red R).Y a m = y) = prob Q (fun R => R.Y a a' m = y) :=
    prob_congr fun R hR => by
      show R.Y a a m = y ↔ _
      rw [(hS R hR).2 a a a' m]
  rw [e1, e2, e3, hs a' a m m' y]

/-- `NDE(a)` of the original counterfactuals, read off an expanded law. -/
lemma nde_push_eq (Q : XRT → ℝ) (a : Bool) :
    nde a (push Q) = prob Q (fun R => R.Y 𝟙 𝟙 (R.M a a) = 𝟙)
      - prob Q (fun R => R.Y 𝟘 𝟘 (R.M a a) = 𝟙) := by
  rw [nde_eq_cw_sub, cw_eq_prob, cw_eq_prob, prob_push, prob_push]; rfl

/-- **No direct effect in distribution forces `SDE(a) = 0`** under `sep1` and
`eq:SWIsep`. -/
theorem sde_zero_of_no_direct {Q : XRT → ℝ} (hS : SepPop Q) (hs : SWIsep Q)
    (h0 : ∀ m, prob Q (fun R => R.Y 𝟙 𝟙 m = 𝟙) = prob Q (fun R => R.Y 𝟘 𝟘 m = 𝟙))
    (a : Bool) : sde a Q = 0 := by
  rw [sde_eq_xcw, xcw_factor hS hs, xcw_factor hS hs, ← sum_sub_distrib]
  exact sum_eq_zero fun m _ => by rw [h0 m, sub_self]

/-! ### `sep1`, `eq:SWIsep` and determinism do not imply `eq:CWI`

`U, W` independent `Bernoulli(1/2)`; `M(0, 0) = U`, `M(0, 1) = W`, `M(1, ·) = 0`;
`Y(a^M, 0, m) = m`, `Y(a^M, 1, m) = m U`.  `A^Y` affects `M`, so `ILsep1` fails,
but only in a way invisible to the marginals. -/

/-- The four response types, indexed by `(U, W)`. -/
def Tb (uw : Bool × Bool) : XRT :=
  ⟨fun aM aY => if aM then 𝟘 else if aY then uw.2 else uw.1,
   fun aY _ m => if aY then m && uw.1 else m⟩

/-- The law `Qb`, uniform on the four types. -/
noncomputable def Qb : XRT → ℝ := pointMass Tb fun _ => 1/4

lemma Qb_law : (∀ R, 0 ≤ Qb R) ∧ ∑ R, Qb R = 1 := by
  refine ⟨pointMass_nonneg fun _ => by norm_num, ?_⟩
  rw [Qb, sum_pointMass]; norm_num [Fintype.sum_prod_type]

lemma sepPop_Qb : SepPop Qb := by
  refine ⟨fun aM aY m => ?_, fun aY aM m y => ?_⟩
  · rw [Qb, prob_pointMass, prob_pointMass]
    cases aM <;> cases aY <;> cases m <;> norm_num [Tb, Fintype.sum_prod_type]
  · rw [Qb, prob_pointMass, prob_pointMass]; rfl

lemma swisep_Qb : SWIsep Qb := by
  intro aM aY m m' y
  rw [Qb, prob_pointMass, prob_pointMass, prob_pointMass]
  cases aM <;> cases aY <;> cases m <;> cases m' <;> cases y <;>
    simp [Tb, Fintype.sum_prod_type] <;> norm_num

/-- **`eq:CWI` fails under `Qb`**: `Y(1, 1) = U = M(0)`. -/
lemma not_cwi_Qb : ¬ CWI (push Qb) := by
  intro h
  have := h 𝟙 𝟘 𝟙 𝟙 𝟙
  simp only [prob_push, Qb, prob_pointMass] at this
  simp [Tb, red, Fintype.sum_prod_type] at this
  norm_num at this

lemma nde_Qb : nde 𝟘 (push Qb) = 0 := by
  rw [nde_push_eq, Qb, prob_pointMass, prob_pointMass]
  simp [Tb, Fintype.sum_prod_type]

lemma sde_Qb : sde 𝟘 Qb = -1/4 := by
  rw [sde_eq_xcw, xcw, xcw, Qb, prob_pointMass, prob_pointMass]
  simp [Tb, Fintype.sum_prod_type]; norm_num

/-- **`sep1`, `eq:SWIsep` and determinism do not imply `eq:CWI`.** -/
theorem sep1_swisep_not_cwi :
    ∃ Q : XRT → ℝ, ((∀ R, 0 ≤ Q R) ∧ ∑ R, Q R = 1) ∧ SepPop Q ∧ SWIsep Q ∧ ¬ CWI (push Q) :=
  ⟨Qb, Qb_law, sepPop_Qb, swisep_Qb, not_cwi_Qb⟩

/-- **Under `sep1`, `eq:SWIsep` and determinism, `SDE(a)` can be non-zero while
`NDE(a) = 0`.** -/
theorem sde_ne_nde_Qb :
    ∃ Q : XRT → ℝ, ((∀ R, 0 ≤ Q R) ∧ ∑ R, Q R = 1) ∧ SepPop Q ∧ SWIsep Q ∧
      nde 𝟘 (push Q) = 0 ∧ sde 𝟘 Q = -1/4 :=
  ⟨Qb, Qb_law, sepPop_Qb, swisep_Qb, nde_Qb, sde_Qb⟩

/-! ### The `U ~ Bernoulli(1/2)` example of Section 3.1

`M(a^M, a^Y) = U` if `a^Y = 0` and `1 - U` if `a^Y = 1`; `Y(a^M, a^Y, m) = m U`. -/

/-- The two response types, indexed by `U`. -/
def Tc (u : Bool) : XRT := ⟨fun _ aY => if aY then !u else u, fun _ _ m => m && u⟩

/-- The law `Qc`, uniform on the two types. -/
noncomputable def Qc : XRT → ℝ := pointMass Tc fun _ => 1/2

lemma Qc_law : (∀ R, 0 ≤ Qc R) ∧ ∑ R, Qc R = 1 := by
  refine ⟨pointMass_nonneg fun _ => by norm_num, ?_⟩
  rw [Qc, sum_pointMass]; norm_num

lemma sepPop_Qc : SepPop Qc := by
  refine ⟨fun aM aY m => ?_, fun aY aM m y => ?_⟩
  · rw [Qc, prob_pointMass, prob_pointMass]
    cases aM <;> cases aY <;> cases m <;> simp [Tc]
  · rw [Qc, prob_pointMass, prob_pointMass]; rfl

/-- `ILsep1` fails: every type in the support is non-separable. -/
lemma not_separable_Tc (u : Bool) : ¬ Separable (Tc u) := fun h => by
  have := h.1 𝟘 𝟘 𝟙; cases u <;> simp [Tc] at this

lemma not_swisep_Qc : ¬ SWIsep Qc := by
  intro h
  have := h 𝟘 𝟘 𝟙 𝟙 𝟙
  rw [Qc, prob_pointMass, prob_pointMass, prob_pointMass] at this
  norm_num [Tc] at this

lemma sde_Qc (a : Bool) : sde a Qc = -1/2 := by
  rw [sde_eq_xcw, xcw, xcw, Qc, prob_pointMass, prob_pointMass]
  norm_num [Tc]

lemma nde_Qc (a : Bool) : nde a (push Qc) = 0 := by
  rw [nde_push_eq, Qc, prob_pointMass, prob_pointMass]
  simp [Tc]

end SeparableBounds
