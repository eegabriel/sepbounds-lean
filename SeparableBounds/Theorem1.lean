import SeparableBounds.CrossWorld

/-!
# Theorem 1, fully-joint tier

> **Theorem 1** (`thm:I_T3`). Under the assumptions of (i) fully-joint
> randomization `eq:Rjoint`, partial-joint randomization `eq:Rsw` or
> total-randomization `totR1`, and (ii) known `A, M, Y` ordering and consistency,
> the sharp bounds for `NDE(a)` are the bounds given in Sjölander (2009).

This file proves the fully-joint case (Section `app:overlap` of the
Supplementary Materials); the other two tiers are in
`SeparableBounds.Randomization`.  Here fully-joint randomization is the statement that a single response-type
distribution `q` is shared by the two arms — equivalently
`Pr(R = r ∣ A = a) = q r` for both `a` — which together with consistency is
exactly membership in `Fjoint p`.  "Sharp bounds" means the least and greatest
attainable values of `NDE(a*)` over that feasible set, so the theorem is stated
as `IsLeast` and `IsGreatest`: each statement contains both the validity of the
bound and its attainment.

`sjLB` and `sjUB` below are the Sjölander (2009) expressions, transcribed in the
form produced by `causaloptim`: writing `p a m y` for
`Pr(M = m, Y = y ∣ A = a)`, the expression `p𝟘𝟙_𝟙` of that output is `p 𝟙 𝟘 𝟙`,
and so on.

The proof factors the estimand into one identified term and one cross-world term,

* `NDE(0) = Pr{Y(1, M(0)) = 1} − Pr(Y = 1 ∣ A = 0)`,
* `NDE(1) = Pr(Y = 1 ∣ A = 1) − Pr{Y(0, M(1)) = 1}`,

and then applies the sharp cross-world bounds of `SeparableBounds.CrossWorld`.
The algebraic identity between the resulting three-term maxima and the published
Sjölander expressions is the content of the four `bridge` lemmas.
-/

namespace SeparableBounds

open Finset

variable {p : Bool → Bool → Bool → ℝ}

/-! ### The Sjölander (2009) bounds -/

/-- The Sjölander (2009) lower bound on `NDE(a*)`. -/
def sjLB (p : Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => max (max (-p 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 - p 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙)
                  (-2 + 2 * p 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙))
             (-1 + p 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘)
  | 𝟙 => max (max (-2 * p 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙)
                  (-1 + p 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙))
             (-p 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘)

/-- The Sjölander (2009) upper bound on `NDE(a*)`. -/
def sjUB (p : Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => min (min (2 * p 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 + p 𝟘 𝟘 𝟙)
                  (p 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘))
             (1 - p 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙)
  | 𝟙 => min (min (p 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 + p 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙)
                  (1 - p 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘))
             (2 - 2 * p 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 - p 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙)

/-! ### Lattice helpers -/

private lemma sub_max_eq (c a b : ℝ) : c - max a b = min (c - a) (c - b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

private lemma sub_min_eq (c a b : ℝ) : c - min a b = max (c - a) (c - b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

private lemma max3_perm (a b c : ℝ) : max (max a b) c = max b (max a c) := by
  rw [max_comm a b, max_assoc]

private lemma min3_perm (a b c : ℝ) : min (min a b) c = min b (min a c) := by
  rw [min_comm a b, min_assoc]

private lemma min3_rot (a b c : ℝ) : min (min a b) c = min c (min a b) := min_comm _ _

private lemma max3_eq {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    max (max a b) c = max (max a' b') c' := by rw [ha, hb, hc]

private lemma max_pair_eq {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    max a (max b c) = max a' (max b' c') := by rw [ha, hb, hc]

private lemma min_pair_eq {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    min a (min b c) = min a' (min b' c') := by rw [ha, hb, hc]

/-! ### The published expressions agree with the cross-world bounds

Each of the four lemmas below matches the three branches of a published
Sjölander expression, term by term, with the three branches of the cross-world
bound of `SeparableBounds.CrossWorld`, after shifting by the identified term.
The branch equalities hold only modulo the two "probabilities sum to one"
constraints, which is why `IsObs p` is needed. -/

lemma sjLB_bridge_false (hp : IsObs p) : sjLB p 𝟘 + pY p 𝟘 = cwMin p 𝟙 := by
  have h0 := total_expand hp 𝟘
  have h1 := total_expand hp 𝟙
  simp only [sjLB, cwMin, pM, pY, Fintype.sum_bool, Bool.not_true]
  rw [← max_add_add_right, ← max_add_add_right, max_comm (0 : ℝ)]
  exact max3_eq (by linarith) (by linarith) (by linarith)

lemma sjUB_bridge_false (hp : IsObs p) : sjUB p 𝟘 + pY p 𝟘 = cwMax p 𝟙 := by
  have h0 := total_expand hp 𝟘
  have h1 := total_expand hp 𝟙
  simp only [sjUB, cwMax, pM, pY, Fintype.sum_bool, Bool.not_true]
  rw [← min_add_add_right, ← min_add_add_right, sub_max_eq, sub_max_eq, min3_perm]
  exact min_pair_eq (by linarith) (by linarith) (by linarith)

lemma sjUB_bridge_true (hp : IsObs p) : pY p 𝟙 - sjUB p 𝟙 = cwMin p 𝟘 := by
  have h0 := total_expand hp 𝟘
  have h1 := total_expand hp 𝟙
  simp only [sjUB, cwMin, pM, pY, Fintype.sum_bool, Bool.not_false]
  rw [sub_min_eq, sub_min_eq, max3_perm]
  exact max_pair_eq (by linarith) (by linarith) (by linarith)

lemma sjLB_bridge_true (hp : IsObs p) : pY p 𝟙 - sjLB p 𝟙 = cwMax p 𝟘 := by
  have h0 := total_expand hp 𝟘
  have h1 := total_expand hp 𝟙
  simp only [sjLB, cwMax, pM, pY, Fintype.sum_bool, Bool.not_false]
  rw [sub_max_eq, sub_max_eq, sub_max_eq, sub_max_eq, min3_rot]
  exact min_pair_eq (by linarith) (by linarith) (by linarith)

/-! ### Theorem 1 -/

/-- **Theorem 1, lower bound.**  Under fully-joint randomization and consistency alone,
the sharp lower bound on `NDE(a*)` is the Sjölander (2009) lower bound: it is
valid for every compatible response-type distribution, and attained by one. -/
theorem thm1_isLeast (hp : IsObs p) (astar : Bool) :
    IsLeast {t | ∃ q ∈ Fjoint p, nde astar q = t} (sjLB p astar) := by
  cases astar
  · obtain ⟨⟨q, hq, hval⟩, hlb⟩ := cw_isLeast hp 𝟙
    simp only [Bool.not_true] at hval hlb
    refine ⟨⟨q, hq, ?_⟩, ?_⟩
    · rw [nde_eq_cw_sub, cw_self hq, hval]
      linarith [sjLB_bridge_false hp]
    · rintro t ⟨q', hq', rfl⟩
      have h := hlb ⟨q', hq', rfl⟩
      rw [nde_eq_cw_sub, cw_self hq']
      linarith [sjLB_bridge_false hp]
  · obtain ⟨⟨q, hq, hval⟩, hub⟩ := cw_isGreatest hp 𝟘
    simp only [Bool.not_false] at hval hub
    refine ⟨⟨q, hq, ?_⟩, ?_⟩
    · rw [nde_eq_cw_sub, cw_self hq, hval]
      linarith [sjLB_bridge_true hp]
    · rintro t ⟨q', hq', rfl⟩
      have h := hub ⟨q', hq', rfl⟩
      rw [nde_eq_cw_sub, cw_self hq']
      linarith [sjLB_bridge_true hp]

/-- **Theorem 1, upper bound.**  Under fully-joint randomization and consistency alone,
the sharp upper bound on `NDE(a*)` is the Sjölander (2009) upper bound. -/
theorem thm1_isGreatest (hp : IsObs p) (astar : Bool) :
    IsGreatest {t | ∃ q ∈ Fjoint p, nde astar q = t} (sjUB p astar) := by
  cases astar
  · obtain ⟨⟨q, hq, hval⟩, hub⟩ := cw_isGreatest hp 𝟙
    simp only [Bool.not_true] at hval hub
    refine ⟨⟨q, hq, ?_⟩, ?_⟩
    · rw [nde_eq_cw_sub, cw_self hq, hval]
      linarith [sjUB_bridge_false hp]
    · rintro t ⟨q', hq', rfl⟩
      have h := hub ⟨q', hq', rfl⟩
      rw [nde_eq_cw_sub, cw_self hq']
      linarith [sjUB_bridge_false hp]
  · obtain ⟨⟨q, hq, hval⟩, hlb⟩ := cw_isLeast hp 𝟘
    simp only [Bool.not_false] at hval hlb
    refine ⟨⟨q, hq, ?_⟩, ?_⟩
    · rw [nde_eq_cw_sub, cw_self hq, hval]
      linarith [sjUB_bridge_true hp]
    · rintro t ⟨q', hq', rfl⟩
      have h := hlb ⟨q', hq', rfl⟩
      rw [nde_eq_cw_sub, cw_self hq']
      linarith [sjUB_bridge_true hp]

end SeparableBounds
