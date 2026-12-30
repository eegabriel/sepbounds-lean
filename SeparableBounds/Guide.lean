import SeparableBounds.Setting2.PathEffects.ThroughL
import SeparableBounds.Setting2.PathEffects.ThroughM
import SeparableBounds.Setting2.PathEffects.ThroughBoth
import SeparableBounds.Setting2.Identification
import SeparableBounds.Setting2.Indirect
import SeparableBounds.Identification
import SeparableBounds.Indirect
import SeparableBounds.Relations

/-!
# Partial identification of natural and separable effects: the Lean proofs

This site is the machine-checked companion to the paper *Partial identification
of natural and separable effects in binary causal mediation* and its
Supplementary Materials.  Each page is a Lean 4 source file with its explanation.
The proofs shown are the ones Lean checks.

## The question

A randomized binary exposure `A` affects a binary outcome `Y` partly through a
binary mediator `M`, and in Setting II also through a binary `L` that precedes `M`.
Unmeasured variables may affect `M` and `Y`, so direct and indirect effects are not
point identified.  The data only confine them to an interval.  The paper asks which
interval, for two kinds of effect:

* the **natural** direct effect
  `NDE(a) = Pr{Y(1, M(a)) = 1} - Pr{Y(0, M(a)) = 1}`;
* the **separable** direct effect
  `SDE(a) = Pr{Y(A^M = a, A^Y = 1) = 1} - Pr{Y(A^M = a, A^Y = 0) = 1}`, which splits
  the exposure into components `A^M` and `A^Y`.

It also asks how the interval depends on the randomization assumption and on the
form of the exclusion restrictions.

## How a sharp bound is stated

A bound is *valid* if no compatible law of the counterfactuals goes beyond it, and
*sharp* if some compatible law attains it.  Lean's `IsLeast S b` says both at once:
`b` belongs to the set `S`, and nothing in `S` is smaller.  `IsGreatest` is the same
for upper bounds.  Theorem 1 under total randomization, for example, reads

    theorem thm1_tot_isLeast (hp : IsObs p) (astar : Bool)
        (hlam : lam ∈ Set.Icc 0 1) :
      IsLeast {t | ∃ qq ∈ Ftot p, nde astar (mix lam qq) = t} (sjLB p astar)

In words: take any observed law `p` and any allocation ratio `lam = Pr(A = 1)`.
Among all pairs `qq` of arm-specific counterfactual laws that satisfy total
randomization and consistency with `p`, the smallest value of `NDE(a*)` is the
Sjölander (2009) lower bound `sjLB`.

## Notation

* `𝟘` and `𝟙` are the two levels of a binary variable.
* A *response type* `RT` lists all of one subject's counterfactuals, `M(a)` and
  `Y(a, m)`.  `RT2` is the version with `L`.  `XRT` and `XRT2` are the expanded
  versions in which each variable may respond to every component of `A`.
* `p a m y` is `Pr(M = m, Y = y ∣ A = a)`, and `p a l m y` adds `L = l`.  The paper
  writes these as `p_{ym·a}` and `p_{yml·a}`, with the indices in the reverse order.
* `prob Q P` is the probability of the event `P` under the law `Q`.
* `Fjoint p`, `Fsw p` and `Ftot p` are the laws compatible with `p` under fully-joint,
  partial-joint and total randomization.  A `2` in a name means Setting II, an `X`
  the expanded model, and `Pop` the population-level exclusions.
* In theorem names, `_sw` is partial-joint and `_tot` is total randomization.  Without
  either, the statement is for fully-joint randomization.
* Names such as `eq:Rsw` or `app:elim` are the labels in the paper's source.  Each is
  followed by its number in the paper, and the list at the end of this page explains
  them.

## Where each result is

Every name links to its statement and proof.

| Paper | Statement in Lean |
| --- | --- |
| Result 1: Robins–Richardson bounds on `NDE(0)`, sharp | `res1_tot_isLeast`, `res1_tot_isGreatest` |
| Result 2: Sjölander bounds for `SDE`, individual-level exclusions | `res2_isLeast`, `res2_isGreatest` |
| Theorem 1: Sjölander bounds for `NDE`, three randomization assumptions | `thm1_isLeast`, `thm1_sw_isLeast`, `thm1_tot_isLeast` |
| Theorem 2: Sjölander bounds for `SDE`, population-level exclusions | `thm2_sw_isLeast`, `thm2_tot_isLeast` |
| Result 3: Tchetgen Tchetgen–Phiri bounds valid | `res3_mem`, `res3_sw_mem`, `res3_tot_mem` |
| Result 3: those bounds not sharp in general | `res3_not_sharp`, `res3_tot_not_sharp` |
| Result 4: the new Fréchet bounds on `NDE(0,0,0)`, sharp | `res4_isLeast`, `res4_tot_isLeast` |
| Theorem 3: Gabriel et al. bounds for `NDE(a, a', a'')`, every index, three randomization assumptions | `thm3_isLeast`, `thm3_sw_isLeast`, `thm3_tot_isLeast` |
| Result 5: Gabriel et al. bounds for `SDE(a_m, a_l)`, every index | `res5_all_isLeast` |
| Result 5: `SDE(a_m, a_l)` and `NDE(a_l, a_m, a_l)` have the same attainable values | `sde2_values_eq` |
| Theorem 3's argument for the path-specific indirect effects `NIE_L`, `NIE_M`, `NIE_LM`, every index | `nieL_isLeast`, `nieM_isLeast`, `nieLM_isLeast` |
| Theorem 4: Gabriel et al. bounds for `SDE(a, a)` | `thm4_sw_isLeast_gab`, `thm4_tot_isLeast_gab` |
| Theorem 4 fails without `sep2K` | `thm4_tot_needs_sep2K` |
| Total and separable indirect effects, Sections S1 and S7 | `nie_isLeast`, `sie_totPop_isLeast`, `nie2_isLeast`, `sie2_totPop_isLeast` |
| Remarks 1 and 2: identification under total randomization | `nde_identified_tot`, `sde_identified_tot` |
| Section 3.3: Fréchet bounds inside the wider bounds | `rr_within_sj`, `seq_within_gab` |

Each `_isLeast` in this table has a matching `_isGreatest`.

The page *Scope* lists the remaining differences between Lean and the paper.

## Reading order

For the shortest complete argument, read *Response types*, *The linear programs*,
*Cross-world probability* and *Theorem 1*, then *Weaker randomization*.  *Theorem 2*
shows what changes under population-level exclusions.  Setting II repeats this
pattern with the pair `(L, M)` in place of `M`.  For unequal indices, read
`SeparableBounds.Setting2.Transport` and `SeparableBounds.Setting2.Theorem3`.

## Paper labels

| Label | In the paper | What it is |
|---|---|---|
| `eq:Rjoint` | Equation (6) | fully-joint randomization |
| `eq:CWI` | Equation (7) | cross-world independence |
| `eq:Rsw` | Equation (8) | partial-joint randomization |
| `eq:SWI` | Equation (9) | single-world independence |
| `eq:SWIsep` | Equation (11) | single-world independence, expanded model |
| `ILsep1` | Equation (12) | individual-level exclusions |
| `sep1` | Equation (13) | population-level exclusions |
| `eq:Rjoint2` | Equation (16) | fully-joint randomization, Setting II |
| `eq:CW2` | Equation (17) | cross-world independence, Setting II |
| `ILsep2` | Equation (18) | individual-level exclusions, Setting II |
| `eq:Rsw2` | Equation (19) | partial-joint randomization, Setting II |
| `eq:SW2` | Equation (20) | single-world independence, Setting II |
| `eq:SW2sep` | Equation (21) | single-world independence, expanded model, Setting II |
| `sep2` | Equation (22) | population-level exclusions, Setting II |
| `sep2K` | Equation (23) | population-level condition on the pair (L, M) |
| `totR1` | Equation (24) | total randomization |
| `totR2` | Equation (25) | total randomization, Setting II |
| `eq:NDE` | Equation (26) | natural direct effect |
| `eq:NDE2` | Equation (27) | natural direct effect, two mediators |
| `eq:SDE2` | Equation (29) | separable direct effect, two mediators |
| `eq:SCM1` | Equation (30) | structural model, Setting Ia |
| `eq:SCM1ex` | Equation (31) | structural model, Setting Ib |
| `newfrech` | Equation (34) | the new Fréchet bounds |
| `res:I_frechet` | Result 1 | Robins–Richardson bounds |
| `res:I_T4` | Result 2 | Sjölander bounds for SDE, structural model |
| `res:II_frechet_conf` | Result 3 | Tchetgen Tchetgen–Phiri bounds |
| `res:II_frechet_seq` | Result 4 | new Fréchet bounds |
| `res:II_T4` | Result 5 | Gabriel et al. bounds for SDE, structural model |
| `thm:I_T3` | Theorem 1 | Sjölander bounds for NDE |
| `thm:I_T5c` | Theorem 2 | Sjölander bounds for SDE |
| `thm:II_T5b` | Theorem 3 | Gabriel et al. bounds for NDE |
| `thm:II_T6b` | Theorem 4 | Gabriel et al. bounds for SDE |
| `tab:bounds_settingI` | Table 1 | overview, one mediator |
| `sec:settings` | Section 2.3 | the four settings |
| `sec:I_relation` | Section 3.3 | relation between the bounds |
| `eq:obsconstraint` | Equation (S15) | observed-data constraints |
| `eq:Tpopopt` | Equation (S21) | limits on the off-diagonal term |
| `eq:sde2coeff` | Equation (S23) | separable counterfactual as a function of the response type |
| `eq:nde2coeff` | Equation (S24) | natural counterfactual as a function of the response type |
| `eq:nested` | Equation (S27) | nested counterfactuals are linear in the response type law |
| `eq:natcoeff` | Equation (S28) | coefficient vectors of the natural effects |
| `eq:swconstraint_I` | Equation (S29) | tie between arms, partial-joint |
| `eq:totconstraint_I` | Equation (S30) | tie between arms, total |
| `eq:swcrossing` | Equation (S31) | the crossing step |
| `eq:objfactor` | Equation (S32) | the objective as a mixture |
| `eq:imagemax` | Equation (S33) | the two programs have equal optima |
| `eq:bounds_NIEI_1` | Equation (S38) | bounds on SIE(1) |
| `eq:bounds_NIEI_0` | Equation (S39) | bounds on SIE(0) |
| `eq:bounds_SDE_II_1` | Equation (S40) | bounds on SDE(1,1) |
| `eq:bounds_SDE_II_0` | Equation (S41) | bounds on SDE(0,0) |
| `eq:bounds_SIE_II_1` | Equation (S42) | bounds on SIE(1), Setting II |
| `eq:bounds_SIE_II_0` | Equation (S43) | bounds on SIE(0), Setting II |
| `app:indirect` | Section S1 | indirect effects |
| `app:frechet` | Section S2 | Fréchet bounds |
| `app:frechet_I` | Section S2.1 | Fréchet bounds, one mediator |
| `app:frechet_conf` | Section S2.2 | Fréchet bounds, L a confounder |
| `app:linprog` | Section S3 | the linear programs |
| `app:align` | Section S4 | separable and natural contrasts |
| `app:align_IL` | Section S4.1 | Setting I, individual-level exclusions |
| `app:align_pop` | Section S4.2 | Setting I, population-level exclusions |
| `app:align_II_pop` | Section S4.4 | Setting II, population-level exclusions |
| `app:overlap` | Section S5 | same program as the structural model |
| `app:elim` | Section S6 | weakening randomization |
| `app:bounds` | Section S7 | printed bounds |
| `app:NDEbounds_proof` | Section S8 | algebraic comparison of bounds |
-/
