import SeparableBounds.Theorem1
import SeparableBounds.Result1
import SeparableBounds.Setting2.Frechet

/-!
# Relations between the bounds (Section `sec:I_relation`)

> The Fréchet bounds were contained in the Gabriel et al. (2023) bounds for every
> distribution considered.  This follows from sharpness: both sets of bounds are
> sharp, and the assumptions of Result 4 are those of the Gabriel et al. (2023)
> bounds with the single world independence `eq:SW2` added.  The same holds in
> Setting I: … so the Robins and Richardson (2011) bounds are always contained in
> the Sjölander (2009) bounds.

The argument in Lean is exactly this.  The law attaining a Fréchet bound (Result 1
or 4) satisfies single-world independence, so it is also feasible for the
program without it (Theorem 1, or Theorem 3 on the diagonal).  The validity half
of that program then puts the Fréchet bound inside its interval.

Section `app:NDEbounds_proof` of the Supplementary Materials also gives a direct
algebraic proof of the Setting I containment.  This route does not need it.

Both statements hold for `a* = 0`, the case in the paper, and for `a* = 1`.
-/

namespace SeparableBounds

/-- **The Robins–Richardson bounds lie inside the Sjölander bounds**, for every
observed law and both `a*`. -/
theorem rr_within_sj {p : Bool → Bool → Bool → ℝ} (hp : IsObs p) (astar : Bool) :
    sjLB p astar ≤ rrLB p astar ∧ rrUB p astar ≤ sjUB p astar := by
  obtain ⟨q, hq, hv⟩ := (res1_isLeast hp astar).1
  obtain ⟨q', hq', hv'⟩ := (res1_isGreatest hp astar).1
  exact ⟨(thm1_isLeast hp astar).2 ⟨q, hq.1, hv⟩, (thm1_isGreatest hp astar).2 ⟨q', hq'.1, hv'⟩⟩

namespace Setting2

/-- **The bounds `newfrech` of Result 4 lie inside the Gabriel et al. bounds** on
`NDE(a, a, a)`, for every observed law and both `a`.  The Gabriel et al. bounds are
in min-overlap form, `sdeLB2`/`sdeUB2` (Theorem 3 at `a = a' = a''`). -/
theorem seq_within_gab {p : Bool → Bool → Bool → Bool → ℝ} (hp : IsObs2 p) (a : Bool) :
    sdeLB2 p a ≤ seqLB p a ∧ seqUB p a ≤ sdeUB2 p a := by
  obtain ⟨q, hq, hv⟩ := (res4_isLeast hp a).1
  obtain ⟨q', hq', hv'⟩ := (res4_isGreatest hp a).1
  exact ⟨(thm3_diag_isLeast hp a).2 ⟨q, hq.1, hv⟩, (thm3_diag_isGreatest hp a).2 ⟨q', hq'.1, hv'⟩⟩

end Setting2
end SeparableBounds
