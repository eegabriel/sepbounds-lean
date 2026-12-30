import SeparableBounds.Guide

/-!
# Scope: what Lean checks, and what it does not

## What is assumed

No result here is assumed.  Every theorem depends only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## How the assumptions of the paper are represented

* **Known ordering.**  It is built into the response types: `M` takes no `Y` argument
  and `L` takes no `M` argument, as in Section `app:linprog`.
* **Consistency.**  The observed-data equations: arm `a` of `p` is the law of
  `{M(a), Y(a, M(a))}`, with `L(a)` added in Setting II.
* **Randomization.**  Fully-joint randomization is one law shared by both arms.  The
  two weaker assumptions are a pair of laws, one per arm, that agree on the
  probabilities the assumption names.  There is no explicit variable `A`.  This is the
  parameterization of Section `app:elim`, not a derived fact.
* **Determinism.**  The observed data are read off the expanded model where all
  components of `A` are equal.
* **Exclusions and independences.**  The individual-level exclusions `ILsep1` and
  `ILsep2` restrict which response types have positive probability.  The
  population-level exclusions `sep1`, `sep2`, `sep2K` and the independence assumptions
  are equations between probabilities under the population law, the mixture of the
  two arms.

## Where Lean says more than the paper

* The allocation ratio may be anything in `[0, 1]`.
* The Fréchet bounds of Results 1 and 4 hold without positivity.  An undefined
  `Pr(Y = 1 ∣ …)` is replaced by `0` in the lower limit and `1` in the upper, as the
  supplement prescribes.  Result 3 uses the same convention.
* Theorem 3 is proved for every `(a, a', a'')` directly from randomization, consistency and
  the known ordering (`thm3_isLeast`).  It uses only the formulas of Gabriel et al. (2023),
  not their proof.  The same holds for the 24 path-specific indirect effects (`nieL_isLeast`,
  `nieM_isLeast`, `nieLM_isLeast`).  Theorem 1 is likewise independent of Sjölander (2009).
* Results 1 and 4 are proved for both exposure levels.  Theorems 2 and 4 are also
  proved under fully-joint randomization, the case that Tables 1 and 2 list.
* `sep2_isLeast_pce` and `thm4_needs_sep2K` give an explicit law for which Theorem 4
  fails without `sep2K`.  The supplement states the failure without an example.

## Where Lean says less than the paper

* **The structural equation models of Results 2 and 5.**  The paper states these
  results under an NPSEM.  Lean has no NPSEM.  It assumes fully-joint randomization, the
  individual-level exclusions and determinism, which the NPSEM implies, so the bounds are
  valid under the NPSEM.  They are sharp under it as well, for a reason outside Lean:
  Sjölander (2009) and Gabriel et al. (2023) give sharp bounds for the natural effect
  under the NPSEM, and the separable effect is the same function of the response type
  (`sdeCoeff_eq_ndeCoeff`, `sdeCoeff2_eq_ndeCoeff2`).  Section `app:overlap` gives another
  route, with the response type itself as the latent variable.
* **Values between the bounds.**  `IsLeast` and `IsGreatest` concern the two ends.  The
  supplement adds, for Results 1 and 4, that every value in between is attained.  Lean
  does not state this.
* **Negative identification claims.**  That the effects are *not* point identified under
  the weaker assumptions, and that `NDE(a, a', a'')` with `a'' ≠ a` is not identified
  even under `eq:CW2`, are cited in the paper and not proved here.
* **The algebraic comparison in Section `app:NDEbounds_proof`.**  Its conclusion is
  `rr_within_sj`, proved here from sharpness, the argument of Section `sec:I_relation`.
* **The data example and the numeric comparison** are computations, not theorems.
-/
