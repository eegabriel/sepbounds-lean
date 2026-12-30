import SeparableBounds.Setting2.Frechet

/-!
# Result 3 is not sharp

> Unlike the bounds of Result 1, these bounds are not sharp in general; Section
> `app:frechet_conf` of the Supplementary Materials gives an example.

This file formalizes the example of Section `app:frechet_conf` (S2.2).  The observed
law `pR3` has, in arm 1, `Pr(L = l ∣ A = 1) = ½`, `Pr(M = m ∣ A = 1, L = l) = ½` and
`c_lm = Pr(Y = 1 ∣ A = 1, L = l, M = m)` given by
`(c₀₀, c₀₁) = (0.9, 0.05)` and `(c₁₀, c₁₁) = (0.1, 0.95)`.  In arm 0 it has
`Pr(M = m ∣ A = 0) = ½` (with `L = 0` and `Y = 0`, which the example leaves free).

The Tchetgen Tchetgen–Phiri upper bound on `NDE(0)` is then `1` (`ttUB_pR3`), but
every law compatible with `pR3` under consistency and `eq:SW2` has
`NDE(0) ≤ 39/40` (`res3_not_sharp`), at each of the three randomization tiers.

For `l = 0`, `1 - c₀₀ - c₀₁ = 0.05`; for `l = 1`, `1 - c₁₀ - c₁₁ = -0.05`
contributes nothing.  Hence `Pr(V₀ = 0, V₁ = 0) ≥ ½ · 0.05`, and the gap is at least
`0.025 = 1/40`, the number given in the supplement.

The argument is the one in the supplement.  Write `V_m = Y(1, m, L(1))`.
* The event `{Y(1, M(0), L(1)) = 1}` lies in `{V₀ = 1} ∪ {V₁ = 1}`, so the
  cross-world term is at most `1 - Pr(V₀ = 0, V₁ = 0)`.
* Given `L(1) = l`, the lower Fréchet inequality (`prob_and3_ge`) gives
  `Pr(L(1) = l, V₀ = 0, V₁ = 0) ≥ π_l (1 - c_l0 - c_l1)`.  Here `eq:SW2` is used
  twice: `Y(1, l, m) ⫫ L(1)` (`prob_LY_indep`) and `Pr{Y(1, l, m) = 1} = c_lm`
  (`theta2`).
* `1 - c₀₀ - c₀₁ = 1/20`, `π₀ = ½`, and the `l = 1` cell is bounded below by `0`.
-/

namespace SeparableBounds
namespace Setting2

open Finset

section Prob

variable {α : Type*} [Fintype α] {Q : α → ℝ}

/-- The lower Fréchet inequality relative to an event `P`:
`Pr(P ∧ P') + Pr(P ∧ P'') - Pr(P) ≤ Pr(P ∧ P' ∧ P'')`. -/
lemma prob_and3_ge (hQ : ∀ x, 0 ≤ Q x) (P P' P'' : α → Prop) [DecidablePred P]
    [DecidablePred P'] [DecidablePred P''] :
    prob Q (fun x => P x ∧ P' x) + prob Q (fun x => P x ∧ P'' x) - prob Q P
      ≤ prob Q (fun x => P x ∧ P' x ∧ P'' x) := by
  simp only [prob, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : P x <;> by_cases h' : P' x <;> by_cases h'' : P'' x <;>
    simp only [h, h', h'', and_self, and_true, and_false, if_true, if_false] <;>
    linarith [hQ x]

end Prob

variable {p : Bool → Bool → Bool → Bool → ℝ} {q : RT2 → ℝ}

/-- `Pr{L(a) = l} = Pr(L = l ∣ A = a)`, by randomization and consistency. -/
lemma probL_eq (hq : q ∈ Fjoint2 p) (a l : Bool) : prob q (fun r => r.L a = l) = pL p a l := by
  rw [prob_split (fun r => r.M a l), Fintype.sum_bool, probK2_eq hq, probK2_eq hq, pL, add_comm]

/-- `eq:SW2`, marginalized over the mediator: `Y(a, l, m) ⫫ L(a)`. -/
lemma prob_LY_indep (hs : SW2 q) (a l m l' y : Bool) :
    prob q (fun r => r.L a = l' ∧ r.Y a m l = y)
      = prob q (fun r => r.L a = l') * prob q (fun r => r.Y a m l = y) := by
  have e1 := prob_split (Q := q) (P := fun r => r.L a = l' ∧ r.Y a m l = y) (fun r => r.M a l)
  have e2 := prob_split (Q := q) (P := fun r => r.L a = l') (fun r => r.M a l)
  rw [e1, e2, sum_mul]
  refine sum_congr rfl fun m' _ => ?_
  rw [← hs a l m l' m' y]
  exact prob_congr fun r _ => by tauto

/-! ## The observed law -/

/-- `c_lm = Pr(Y = 1 ∣ A = 1, L = l, M = m)` in the example. -/
noncomputable def cR3 (l m : Bool) : ℝ :=
  if l = 𝟙 then (if m = 𝟙 then 19/20 else 1/10) else (if m = 𝟙 then 1/20 else 9/10)

/-- The observed law of the example in Section `app:frechet_conf`. -/
noncomputable def pR3 : Bool → Bool → Bool → Bool → ℝ := fun a l m y =>
  if a = 𝟙 then (if y = 𝟙 then cR3 l m / 4 else (1 - cR3 l m) / 4)
  else (if l = 𝟘 ∧ y = 𝟘 then 1/2 else 0)

lemma pR3_isObs : IsObs2 pR3 := by
  constructor
  · intro a l m y; cases a <;> cases l <;> cases m <;> cases y <;> norm_num [pR3, cR3]
  · intro a; cases a <;> norm_num [pR3, cR3]

lemma pK2_pR3_one (l m : Bool) : pK2 pR3 𝟙 l m = 1/4 := by
  cases l <;> cases m <;> norm_num [pK2, pR3, cR3, Fintype.sum_bool]

lemma pL_pR3_one (l : Bool) : pL pR3 𝟙 l = 1/2 := by
  rw [pL, pK2_pR3_one, pK2_pR3_one]; norm_num

lemma pY2_pR3_zero : pY2 pR3 𝟘 = 0 := by
  simp [pY2, pR3]

/-- The Tchetgen Tchetgen–Phiri upper bound on `NDE(0)` is `1` for `pR3`. -/
lemma ttUB_pR3 : ttUB pR3 𝟘 = 1 := by
  have hc : ∀ l m, cHi2 pR3 𝟙 l m = cR3 l m := fun l m => by
    rw [cHi2, pK2_pR3_one, if_neg (by norm_num)]
    cases l <;> cases m <;> norm_num [pR3, cR3]
  have hm : ∀ m, pM2 pR3 𝟘 m = 1/2 := fun m => by
    cases m <;> norm_num [pM2, pK2, pR3, Fintype.sum_bool]
  simp only [ttUB, ttMax, Bool.not_true, hm, hc, pL_pR3_one, pY2_pR3_zero, Fintype.sum_bool]
  norm_num [cR3]

/-! ## The bound on the attainable values -/

section Feasible

variable (hq : q ∈ FswiII pR3)
include hq

/-- `Pr{Y(1, l, m) = 1} = c_lm`, by `eq:SW2`, randomization and consistency. -/
lemma probY_pR3 (l m : Bool) : prob q (fun r => r.Y 𝟙 m l = 𝟙) = cR3 l m := by
  have h := theta2 hq 𝟙 l m
  rw [pK2_pR3_one] at h
  have e : pR3 𝟙 l m 𝟙 = cR3 l m / 4 := by simp [pR3]
  rw [e] at h; linarith

/-- `Pr{L(1) = l, Y(1, l, m) = 0} = π_l (1 - c_lm)`. -/
lemma probLY0_pR3 (l m : Bool) :
    prob q (fun r => r.L 𝟙 = l ∧ r.Y 𝟙 m l = 𝟘) = 1/2 * (1 - cR3 l m) := by
  have hn := Fj2_nonneg hq.1
  have hs := Fj2_sum_one hq.1
  rw [prob_LY_indep hq.2, probL_eq hq.1, pL_pR3_one, ← probY_pR3 hq l m, ← prob_not hs]
  congr 1
  exact prob_congr fun r _ => by cases r.Y 𝟙 m l <;> simp

/-- The cross-world term of `NDE(0)` is at most `39/40`. -/
lemma crossL_le_pR3 : prob q (fun r => r.Y 𝟙 (r.M 𝟘 (r.L 𝟘)) (r.L 𝟙) = 𝟙) ≤ 39/40 := by
  have hn := Fj2_nonneg hq.1
  have hs := Fj2_sum_one hq.1
  -- `{V_{M(0)} = 1}` misses `{V₀ = 0, V₁ = 0}`
  have h1 : prob q (fun r => r.Y 𝟙 (r.M 𝟘 (r.L 𝟘)) (r.L 𝟙) = 𝟙)
      ≤ 1 - prob q (fun r => r.Y 𝟙 𝟘 (r.L 𝟙) = 𝟘 ∧ r.Y 𝟙 𝟙 (r.L 𝟙) = 𝟘) := by
    rw [← prob_not hs]
    refine prob_mono hn fun r h ⟨h0, h1⟩ => ?_
    cases hm : r.M 𝟘 (r.L 𝟘) <;> simp_all
  -- split on `L(1)` and apply the Fréchet inequality in each cell
  have h2 : ∀ l, 1/2 * (1 - cR3 l 𝟘 - cR3 l 𝟙)
      ≤ prob q (fun r => (r.Y 𝟙 𝟘 (r.L 𝟙) = 𝟘 ∧ r.Y 𝟙 𝟙 (r.L 𝟙) = 𝟘) ∧ r.L 𝟙 = l) := by
    intro l
    have h := prob_and3_ge hn (fun r => r.L 𝟙 = l) (fun r => r.Y 𝟙 𝟘 l = 𝟘)
      (fun r => r.Y 𝟙 𝟙 l = 𝟘)
    rw [probLY0_pR3 hq, probLY0_pR3 hq, probL_eq hq.1, pL_pR3_one] at h
    have e : prob q (fun r => (r.Y 𝟙 𝟘 (r.L 𝟙) = 𝟘 ∧ r.Y 𝟙 𝟙 (r.L 𝟙) = 𝟘) ∧ r.L 𝟙 = l)
        = prob q (fun r => r.L 𝟙 = l ∧ r.Y 𝟙 𝟘 l = 𝟘 ∧ r.Y 𝟙 𝟙 l = 𝟘) :=
      prob_congr fun r _ => ⟨fun ⟨⟨h0, h1⟩, hl⟩ => ⟨hl, hl ▸ h0, hl ▸ h1⟩,
        fun ⟨hl, h0, h1⟩ => ⟨⟨hl ▸ h0, hl ▸ h1⟩, hl⟩⟩
    rw [e]; linarith
  have h3 := add_le_add (h2 𝟘) (prob_nonneg (P := fun r =>
    (r.Y 𝟙 𝟘 (r.L 𝟙) = 𝟘 ∧ r.Y 𝟙 𝟙 (r.L 𝟙) = 𝟘) ∧ r.L 𝟙 = 𝟙) hn)
  have hsplit := prob_split (Q := q)
    (P := fun r => r.Y 𝟙 𝟘 (r.L 𝟙) = 𝟘 ∧ r.Y 𝟙 𝟙 (r.L 𝟙) = 𝟘) (fun r => r.L 𝟙)
  rw [Fintype.sum_bool] at hsplit
  norm_num [cR3] at h3
  linarith

/-- `NDE(0) ≤ ttUB - 1/40` at every compatible law. -/
lemma ndeL_le_pR3 : ndeL 𝟘 q ≤ ttUB pR3 𝟘 - 1/40 := by
  have hd := (nde2_eq_crossT hq.1 𝟘).2
  rw [crossT, pY2_pR3_zero] at hd
  rw [ndeL, hd, ttUB_pR3]
  linarith [crossL_le_pR3 hq]

end Feasible

/-! ## Result 3 is not sharp, at every randomization tier -/

lemma FswiII_pR3_nonempty : (FswiII pR3).Nonempty := by
  obtain ⟨q, hq, -⟩ := seq_attain_min pR3_isObs 𝟙
  exact ⟨q, hq⟩

/-- **Result 3 is not sharp** (fully-joint randomization).  For the observed law
`pR3`, laws compatible with it under consistency and `eq:SW2` exist, and at every
one of them `NDE(0)` is at least `1/40` below the Tchetgen Tchetgen–Phiri upper
bound. -/
theorem res3_not_sharp :
    (FswiII pR3).Nonempty ∧ ∀ q ∈ FswiII pR3, ndeL 𝟘 q ≤ ttUB pR3 𝟘 - 1/40 :=
  ⟨FswiII_pR3_nonempty, fun _ hq => ndeL_le_pR3 hq⟩

/-- The Tchetgen Tchetgen–Phiri upper bound is not the largest attainable value. -/
theorem res3_not_isGreatest : ¬ IsGreatest {t | ∃ q ∈ FswiII pR3, ndeL 𝟘 q = t} (ttUB pR3 𝟘) := by
  rintro ⟨⟨q, hq, h⟩, -⟩
  have := ndeL_le_pR3 hq
  linarith

/-- **Result 3 is not sharp under total randomization.** -/
theorem res3_tot_not_sharp {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (FtotSWII pR3 lam).Nonempty ∧
      ∀ qq ∈ FtotSWII pR3 lam, ndeL 𝟘 (mix2 lam qq) ≤ ttUB pR3 𝟘 - 1/40 := by
  refine ⟨?_, fun qq hqq => ndeL_le_pR3 ((mix2_image_FtotSWII hlam).subset ⟨qq, hqq, rfl⟩)⟩
  have h := FswiII_pR3_nonempty
  rw [← mix2_image_FtotSWII hlam] at h
  exact Set.image_nonempty.1 h

/-- **Result 3 is not sharp under partial-joint randomization.** -/
theorem res3_sw_not_sharp {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (FswSWII pR3 lam).Nonempty ∧
      ∀ qq ∈ FswSWII pR3 lam, ndeL 𝟘 (mix2 lam qq) ≤ ttUB pR3 𝟘 - 1/40 := by
  refine ⟨?_, fun qq hqq => ndeL_le_pR3 ((mix2_image_FswSWII hlam).subset ⟨qq, hqq, rfl⟩)⟩
  have h := FswiII_pR3_nonempty
  rw [← mix2_image_FswSWII hlam] at h
  exact Set.image_nonempty.1 h

end Setting2
end SeparableBounds
