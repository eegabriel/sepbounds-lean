import SeparableBounds.Witness

/-!
# Sharp bounds on the cross-world probability

This file combines the validity certificates of `SeparableBounds.Programs` with
the explicit witness of `SeparableBounds.Witness` to give the sharp bounds on the
cross-world probability `Pr{Y(a, M(a')) = 1}` with `a' = 1 - a`, over the
joint-randomization feasible set.

Both halves of the two theorems below are stated as `IsLeast` / `IsGreatest` on
the set of attainable values, so each single statement carries both validity and
sharpness.  Everything else in the development is a corollary of these two
theorems.
-/

namespace SeparableBounds

open Finset

variable {p : Bool → Bool → Bool → ℝ}

/-- The sharp lower bound on `Pr{Y(a, M(1-a)) = 1}`. -/
def cwMin (p : Bool → Bool → Bool → ℝ) (a : Bool) : ℝ :=
  max 0 (max (p a 𝟙 𝟙 - pM p (!a) 𝟘) (p a 𝟘 𝟙 - pM p (!a) 𝟙))

/-- The sharp upper bound on `Pr{Y(a, M(1-a)) = 1}`. -/
def cwMax (p : Bool → Bool → Bool → ℝ) (a : Bool) : ℝ :=
  1 - max 0 (max (p a 𝟙 𝟘 - pM p (!a) 𝟘) (p a 𝟘 𝟘 - pM p (!a) 𝟙))

/-- **Sharp lower bound on the cross-world probability.**  Validity is the three
weak-duality certificates; sharpness is the northwest-corner witness with
`w₀ = 1`. -/
theorem cw_isLeast (hp : IsObs p) (a : Bool) :
    IsLeast {t | ∃ q ∈ Fjoint p, cw a (!a) q = t} (cwMin p a) := by
  constructor
  · refine ⟨wq p a 𝟙, wq_mem_Fjoint hp a 𝟙, ?_⟩
    rw [cw_wq hp a 𝟙, if_pos rfl, wS_eq hp a 𝟙, cwMin]
    exact max_add_max (by linarith [two_cells_le_one hp a 𝟙, pM_add_pM hp (!a)])
  · rintro t ⟨q, hq, rfl⟩
    rw [cwMin]
    exact max_le (cw_nonneg hq a (!a))
      (max_le (cw_ge_lo_one hq a (!a)) (cw_ge_lo_zero hq a (!a)))

/-- **Sharp upper bound on the cross-world probability.**  Sharpness is the same
witness with `w₀ = 0`, which additionally sets the free coordinate `Y(a, 1-Z)`
to `1`. -/
theorem cw_isGreatest (hp : IsObs p) (a : Bool) :
    IsGreatest {t | ∃ q ∈ Fjoint p, cw a (!a) q = t} (cwMax p a) := by
  constructor
  · refine ⟨wq p a 𝟘, wq_mem_Fjoint hp a 𝟘, ?_⟩
    rw [cw_wq hp a 𝟘, if_neg (by simp), wS_eq hp a 𝟘, cwMax]
    congr 1
    exact max_add_max (by linarith [two_cells_le_one hp a 𝟘, pM_add_pM hp (!a)])
  · rintro t ⟨q, hq, rfl⟩
    rw [cwMax, sub_eq_add_neg, ← sub_eq_add_neg, le_sub_iff_add_le]
    have h1 := cw_le_one hq a (!a)
    have h2 := cw_le_hi_one hq a (!a)
    have h3 := cw_le_hi_zero hq a (!a)
    have : max 0 (max (p a 𝟙 𝟘 - pM p (!a) 𝟘) (p a 𝟘 𝟘 - pM p (!a) 𝟙)) ≤ 1 - cw a (!a) q :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith

end SeparableBounds
