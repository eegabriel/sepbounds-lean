# SeparableBounds

A [Lean 4](https://lean-lang.org/) formalization of the main theorems of

> *Partial identification of natural and separable effects in binary causal
> mediation*, and its Supplementary Materials.

The repository also builds a [website](https://eegabriel.github.io/sepbounds-lean/), one
page per source file, that explains each statement next to its proof.  Start with `SeparableBounds/Guide.lean` (the landing
page) and `SeparableBounds/Scope.lean` (what is and is not proved).

Everything is sorry-free and depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — checked by
`SeparableBounds/Smoke.lean`.

"Sharp bounds" is formalized as `IsLeast` / `IsGreatest` on the set of
attainable values of the estimand over the feasible set, so **each statement
contains both halves** of the claim: the bound holds for every compatible law
(validity), and some compatible law attains it (sharpness).

## Coverage

### Setting I — one measured binary mediator (complete)

| Paper | Lean | File |
|---|---|---|
| **Theorem 1** (`thm:I_T3`), fully-joint randomization `eq:Rjoint` | `thm1_isLeast`, `thm1_isGreatest` | `Theorem1.lean` |
| **Theorem 1**, partial-joint randomization `eq:Rsw` | `thm1_sw_isLeast`, `thm1_sw_isGreatest` | `Randomization.lean` |
| **Theorem 1**, total randomization `totR1` | `thm1_tot_isLeast`, `thm1_tot_isGreatest` | `Randomization.lean` |
| **Result 2** (`res:I_T4`) — individual-level exclusions `ILsep1`, determinism; NPSEM replaced by fully-joint randomization | `res2_isLeast`, `res2_isGreatest` (and `res2_sw_*` under `eq:Rsw`) | `Result2.lean` |
| **Theorem 2** (`thm:I_T5c`) — population-level `sep1`, determinism, total randomization `totR1` | `thm2_tot_isLeast`, `thm2_tot_isGreatest` | `Theorem2.lean` |
| **Theorem 2**, partial-joint randomization `eq:Rsw` | `thm2_sw_isLeast`, `thm2_sw_isGreatest` | `Theorem2.lean` |

Theorem 2 also holds with one law shared by the arms (`thm2_joint_*`, on
`FpopX`); the two tiers above are reduced to that case.

### Setting II — two measured mediators

| Paper | Lean | File |
|---|---|---|
| Response types, 16384 of them; `NDE(a, a', a'')`, eq. `eq:NDE2` | `RT2`, `card_RT2`, `nde2` | `Setting2/ResponseTypes.lean` |
| **Theorem 3** (`thm:II_T5b`), randomization half: the three tiers give the same attainable values of `NDE(a, a', a'')`, for every index triple | `nde2_sw_values_eq`, `nde2_tot_values_eq` | `Setting2/ResponseTypes.lean` |
| **Theorem 3**, every `(a, a', a'')`: the Gabriel et al. (2023) bounds are sharp under all three randomization assumptions | `thm3_isLeast`, `thm3_isGreatest`, `thm3_sw_*`, `thm3_tot_*` | `Setting2/Theorem3.lean` |
| **Result 5**, every `(a_m, a_l)`: sharp bounds are those of `NDE(a_l, a_m, a_l)` | `res5_all_isLeast`, `res5_all_isGreatest`, `res5_all_sw_*` | `Setting2/Theorem3.lean` |
| **Theorem 3** at `a = a' = a''`: sharp bounds `[sdeLB2, sdeUB2]` (fully-joint, total and partial-joint randomization) | `thm3_diag_isLeast`, `thm3_diag_isGreatest`, `thm3_diag_tot_*`, `thm3_diag_sw_*` | `Setting2/Witness.lean` |
| **Result 5** (`res:II_T4`): `SDE(a_m, a_l)` under `ILsep2` has the attainable values of `NDE(a_l, a_m, a_l)`; at `a_m = a_l` its sharp bounds are `[sdeLB2, sdeUB2]` | `sde2_values_eq`, `sde2_sw_values_eq`, `res5_isLeast`, `res5_isGreatest` | `Setting2/Separable.lean`, `Setting2/Witness.lean` |
| Population-level `sep2`, `sep2K` | `Sep2`, `Sep2K` | `Setting2/Population.lean` |
| **Theorem 4** (`thm:II_T6b`, `a_m = a_l`), total randomization `totR2` | `thm4_tot_isLeast`, `thm4_tot_isGreatest` | `Setting2/Witness.lean` |
| **Theorem 4**, partial-joint randomization `eq:Rsw2` | `thm4_sw_isLeast`, `thm4_sw_isGreatest` | `Setting2/Witness.lean` |
| **Theorem 4**, fully-joint randomization `eq:Rjoint2` (listed in Table 2, not in the theorem statement) | `thm4_joint_isLeast`, `thm4_joint_isGreatest` | `Setting2/Witness.lean` |
| The printed displays `eq:bounds_SDE_II_1`, `eq:bounds_SDE_II_0` equal `sdeLB2`/`sdeUB2` | `gabLB2_eq`, `gabUB2_eq` | `Setting2/Gabriel.lean` |
| Theorem 3 (diagonal), Result 5, Theorem 4 restated with the printed displays | `thm3_diag_*_gab`, `thm3_diag_tot_*_gab`, `thm3_diag_sw_*_gab`, `res5_*_gab`, `thm4_joint_*_gab`, `thm4_tot_*_gab`, `thm4_sw_*_gab` | `Setting2/Gabriel.lean` |
| **Theorem 4 needs `sep2K`** (`app:align_II_pop`): for one observed law, a law satisfying `sep2` but not `sep2K` has `SDE(0, 0) = 0`, below the Gabriel et al. lower limit `2/5`; single-law, total and partial-joint tiers | `thm4_needs_sep2K`, `thm4_tot_needs_sep2K`, `thm4_sw_needs_sep2K`, `sep2_isLeast_pce` | `Setting2/Sep2KNeeded.lean` |

The bounds are stated in min-overlap form: with `k_x = Pr(K = x ∣ A = 1-b)` and
`c_{x,w} = Pr(K = x, Y = w ∣ A = b)` over the four cells `x = (l, m)`,
`Pr{Y(b, K(1-b)) = 1}` ranges over
`[max{0, max_x (k_x + c_{x,1} - 1)}, 1 - max{0, max_x (k_x + c_{x,0} - 1)}]`
(`ovMin2`, `ovMax2`), and `sdeLB2`/`sdeUB2` add the identified term.  These are
five-branch expressions, the same count as the Gabriel et al. (2023) displays
`eq:bounds_SDE_II_*`.  `Setting2/Gabriel.lean` transcribes those displays
(`gabLB2`, `gabUB2`) and proves them equal to the min-overlap form for every
observed law: each printed branch equals one min-overlap branch once each arm's
cells sum to one.  The `branch_eq` tactic of `Bridge.lean` does the matching.
The supplement prints the bounds only for `a = a' = a''`.  The other six pairs are
transcribed from the supplement of Gabriel et al. (2023),
<https://sachsmc.github.io/twomediatorbounds/bounds-lookup.html>, which writes
`p_{y m₁ m₂·x}` with `L` before `M`, the reverse of `p_{yml·a}` here.

The supplement states that Theorem 4 fails under `sep2` alone, without an example.
The example in Lean has three expanded response
types.  `L` and `Y` are separable in each.  `M(A^M = 0, l = 0)` is swapped in
the world `(A^L, A^M, A^Y) = (0, 0, 1)`, which leaves every marginal law
unchanged, because `Pr{M(A^M = 0, l = 0) = 1} = 1/2`.  In that world every
subject has `M = 1`, so `sep2K` fails.

### Indirect effects (Section S1)

| Paper | Lean | File |
|---|---|---|
| `NIE(a)` (Setting I): sharp bounds under fully-joint, total and partial-joint randomization | `nie_isLeast`, `nie_isGreatest`, `nie_tot_*`, `nie_sw_*` | `Indirect.lean` |
| `SIE(a)` (Setting I) under `ILsep1` (Result 2's counterpart, also `eq:Rsw`) and under `sep1` (Theorem 2's counterpart, all tiers) | `sie_joint_*`, `sie_sw_*`, `sie_pop_*`, `sie_totPop_*`, `sie_swPop_*` | `Indirect.lean` |
| The printed displays `eq:bounds_NIEI_1`, `eq:bounds_NIEI_0` | `nieLBprint_eq`, `nieUBprint_eq` | `Indirect.lean` |
| `NIE(a)` (Setting II): sharpness of the cross-world limits, then the bounds at all tiers | `cw2_isLeast`, `cw2_isGreatest`, `nie2_isLeast`, `nie2_isGreatest`, `nie2_tot_*`, `nie2_sw_*` | `Setting2/Indirect.lean` |
| `SIE(a)` (Setting II) under `ILsep2` (Result 5's counterpart) and under `sep2`, `sep2K` (Theorem 4's counterpart, all tiers) | `sie2_joint_*`, `sie2_sw_*`, `sie2_pop_*`, `sie2_totPop_*`, `sie2_swPop_*` | `Setting2/Indirect.lean` |
| The printed displays `eq:bounds_SIE_II_1`, `eq:bounds_SIE_II_0` | `sieLB2print_eq`, `sieUB2print_eq`, `sie2_pop_*_print` | `Setting2/Indirect.lean` |
| `NIE_L`, `NIE_M`, `NIE_LM` (Setting II), every `(a, a', a'')`: the Gabriel et al. (2023) bounds are sharp under all three randomization assumptions | `nieL_*`, `nieM_*`, `nieLM_*` (and `_sw_`, `_tot_`) | `Setting2/PathEffects/*.lean` |
| `NIE(a) = NIE_L(a,1,1) + NIE_M(a,0,1) + NIE_LM(a,0,0)` | `nie2_eq_paths` | `Setting2/PathEffects.lean` |
| Total-effect decompositions `NDE(1) + NIE(0) = NDE(0) + NIE(1) = TE`, and the separable ones | `nde_add_nie`, `sde_add_sie`, `nde2_add_nie2`, `sde2_add_sie2` (and primed) | both files |

Each indirect effect is an identified probability plus or minus the
cross-world probability that also drives the direct effect:
`NIE(1) = Pr(Y = 1 ∣ A = 1) - Pr{Y(1, M(0)) = 1}` and
`NIE(0) = Pr{Y(0, M(1)) = 1} - Pr(Y = 1 ∣ A = 0)`, and likewise in Setting II
with `K = (L, M)`.  The sharp limits on that probability give the bounds
(`isLeast_shift`, `isLeast_flip` in `Bridge.lean`), on the same feasible sets as
the direct effects.

### The Fréchet results — single-world independence, cross-world independence violated

| Paper | Lean | File |
|---|---|---|
| **Result 1** (`res:I_frechet`): under consistency and `eq:SWI`, the sharp bounds on `NDE(a*)` are Robins and Richardson's, under fully-joint, partial-joint or total randomization | `res1_isLeast`, `res1_isGreatest`, `res1_sw_*`, `res1_tot_*` | `Result1.lean` |
| **Result 4** (`res:II_frechet_seq`, eq. `newfrech`): under consistency and `eq:SW2`, the sharp bounds on `NDE(a, a, a)`, all three tiers | `res4_isLeast`, `res4_isGreatest`, `res4_sw_*`, `res4_tot_*` | `Setting2/Frechet.lean` |
| **Result 3** (`res:II_frechet_conf`): the Tchetgen Tchetgen–Phiri bounds on the `L`-marginal `NDE(a*)` are valid, all three tiers | `res3_mem`, `res3_tot_mem`, `res3_sw_mem` | `Setting2/Frechet.lean` |
| **Result 3 is not sharp** (example of `app:frechet_conf`): for one observed law the upper bound is `1` but every compatible law has `NDE(0) ≤ 39/40`, all three tiers | `res3_not_sharp`, `res3_not_isGreatest`, `res3_tot_not_sharp`, `res3_sw_not_sharp` | `Setting2/Result3Sharpness.lean` |

`SW2` is `eq:SW2`, `Y(a, l, m) ⫫ {M(a, l), L(a)}`.  The condition `M(a, l) ⫫ L(a)` is
not part of it.  It is a separate predicate, `ML2`, and no validity proof uses it.
The laws attaining Result 4's bounds satisfy it (`exists_swi2`), so Result 4 is sharp
with or without it, as the supplement says.

### Relations between the bounds (Section `sec:I_relation`)

| Paper | Lean | File |
|---|---|---|
| The Robins–Richardson bounds lie inside the Sjölander bounds (from sharpness: the R&R attaining law is feasible for Theorem 1) | `rr_within_sj` | `Relations.lean` |
| The bounds `newfrech` of Result 4 lie inside the Gabriel et al. bounds on `NDE(a, a, a)` | `Setting2.seq_within_gab` | `Relations.lean` |

Single-world independence is a nonlinear constraint on the response-type law
(`SWI`, `SW2`), imposed on the population law, i.e. on the `π`-mixture of the
arms.  The bounds are stated with `Pr(Y = 1 ∣ A = a, M = m)` replaced by `cLo`
(`0` where the conditioning cell is empty) in the lower limit and `cHi` (`1`
there) in the upper.  This is the supplement's convention for empty cells, and
the bounds stay sharp with it.  Results 1 and 4 are stated for both `a* = 0`,
the case in the paper, and `a* = 1`.

*Validity* is the Fréchet step on each summand (`frechet_cell`).  The single
use of independence turns `Pr{M(a) = m, Y(a, m) = 1} = p_{1m·a}` into
`Pr{Y(a, m) = 1} = p_{1m·a} / Pr(M = m ∣ A = a)`.  In Result 4 the mediator term
`Pr{L(0) = l, M(0, l) = m}` is an observed-data cell by consistency alone, so the
validity half does not use `M(0, l) ⫫ L(0)`.

*Sharpness* (`exists_swi`, `exists_swi2`) is the supplement's construction,
regrouped into two independent blocks: world-`a` mediators with world-`(1-a)`
outcomes, and the reverse (`blockLaw`, `Independence.lean`).  Every single-world
pair has one member in each block, so independence holds by construction.  Inside
the second block the outcomes are conditionally independent given the mediator
`M(1-a)` or `K = (L(1-a), M(1-a, L(1-a)))` (`cpl`).

### Point identification and the claims of Section 3.1

| Paper | Lean | File |
|---|---|---|
| **Remark 1**: `NDE(a)` is identified under `eq:CWI` and consistency, with fully-joint, partial-joint or total randomization | `nde_identified`, `nde_identified_sw`, `nde_identified_tot` (functional `idNDE`) | `Identification.lean` |
| `SDE(a_m)` is identified, with the same functional, under determinism, `sep1` (or `ILsep1`) and `eq:SWIsep`; **Remark 2** is the total-randomization case | `sde_identified`, `sde_identified_IL`, `sde_identified_sw`, `sde_identified_tot` | `Identification.lean` |
| Determinism + `ILsep1` + `eq:SWIsep` ⟹ `eq:CWI` | `cwi_of_ILsep1` | `Identification.lean` |
| `sep1` + `eq:SWIsep` + determinism do not imply `eq:CWI` | `sep1_swisep_not_cwi` | `Identification.lean` |
| The `U ~ Bernoulli(1/2)` example: `sep1` holds, `ILsep1` and `eq:SWIsep` fail, `SDE(a) = -1/2`, `NDE(a) = 0` | `sepPop_Qc`, `not_separable_Tc`, `not_swisep_Qc`, `sde_Qc`, `nde_Qc` | `Identification.lean` |
| Under `sep1` + `eq:SWIsep`, no direct effect of `A^Y` in distribution forces `SDE(a) = 0` | `sde_zero_of_no_direct` | `Identification.lean` |
| `NDE(a, a', a)` is identified under `eq:CW2` and consistency, all three tiers (extended Remark 1) | `nde2_identified`, `nde2_identified_sw`, `nde2_identified_tot` (functional `idNDE2`) | `Setting2/Identification.lean` |
| `SDE(a_m, a_l)` is identified with the functional of `NDE(a_l, a_m, a_l)` under determinism, `sep2` and `eq:SW2sep`, for every `(a_m, a_l)` and all tiers; `sep2K` is not needed | `sde2_identified`, `sde2_identified_IL`, `sde2_identified_sw`, `sde2_identified_tot` | `Setting2/Identification.lean` |
| `sep2` + `eq:SW2sep` + `eq:CW2` ⟹ `sep2K` | `sep2K_of_cw2` | `Setting2/Identification.lean` |

Positivity is assumed as `0 < Pr(M = m ∣ A = a)` (Setting I) and
`0 < Pr(L = l, M = m ∣ A = a)` (Setting II) for every cell.

**When `SDE` and `NDE` can differ.**  Section 3.1 says that `SDE(a_m) ≠ 0` with
`NDE(a) = 0` cannot occur under `ILsep1` together with `eq:SWIsep`.  This holds, and
already under `ILsep1` alone, because then `SDE(a) = NDE(a)` (`nde_push`).  It would
not hold with `sep1` in place of `ILsep1`: take `U, W` independent `Bernoulli(1/2)`,
`M(0, 0) = U`, `M(0, 1) = W`, `M(1, ·) = 0`, `Y(·, 0, m) = m`, `Y(·, 1, m) = m U`.  Then
`sep1`, `eq:SWIsep` and determinism hold, `NDE(0) = 0`, and `SDE(0) = -1/4`
(`sde_ne_nde_Qb`).

### Not formalized

* The NPSEM itself, for Results 2 and 5.  Lean states them under fully-joint
  randomization, the individual-level exclusions and determinism, which the NPSEM
  implies.  Sharpness under the NPSEM follows outside Lean, from the cited sharp bounds
  for the natural effects and the alignment proved here, or from the canonical model of
  `app:overlap`.
* Randomization as "one law of `R` reproduces both arms" is taken as the
  definition of `A ⫫ R`; there is no explicit `A` variable.  For a finite type
  space the two are equivalent, but the equivalence is not a Lean theorem.

The direct algebraic proof of `app:NDEbounds_proof` is not formalized either; its
conclusion is `rr_within_sj`.  Also not formalized: that every
value between the bounds of Results 1 and 4 is attained, and the paper's claims that an
effect is *not* identified.

### Known ordering

Every result now lists the known ordering `A, M, Y` (or `A, L, M, Y`) among its
assumptions.  As Section S3 (`app:linprog`) says, the ordering enters through the
definition of the response type, not through any independence assumption.
`RT` and `RT2` build it in: `M` takes no `Y` argument and `L` takes no `M`
argument.

## Correspondence of the supporting definitions

| Paper | Lean |
|---|---|
| Response type `r = (R_M, R_Y)`, 64 of them | `RT`, `card_RT` |
| Observed-data constraints, eq. `eq:obsconstraint` | `obs`, `Fjoint` |
| `Pr{Y(a, M(a')) = 1}` | `cw a a'` |
| `Pr{Y(A^M = a_m, A^Y = a_y) = 1}` | `xcw a_y a_m` |
| `Pr{Y(a_y, L(a), M(a, L(a))) = 1}`; `Pr{Y(A^L = a, A^M = a, A^Y = a_y) = 1}` | `Setting2.cw2 a_y a`; `Setting2.xcw2 a_y a` |
| `NIE(a)`, `SIE(a_y)` (Section S1) | `nie`, `sie`, `Setting2.nie2`, `Setting2.sie2` |
| `eq:CWI`, `eq:SWIsep`, `eq:CW2`, `eq:SW2sep` | `CWI`, `SWIsep`, `Setting2.CW2`, `Setting2.SW2sep` (and `Setting2.CW2ML`) |
| `NDE(a*)`, eq. `eq:NDE`; `SDE(a)`, eq. `eq:SDE` | `nde astar`; `sde a` |
| Sjölander (2009) bounds | `sjLB`, `sjUB` |
| Fully-joint program | `Fjoint`, `FjointX`, `Fjoint2`, `FjointX2` |
| Partial-joint program, eq. `eq:swconstraint_I` | `Fsw`, `FswX`, `Fsw2`, `FswX2`, `FswPopX`, `FswPopX2` |
| Total-randomization program, eq. `eq:totconstraint_I` | `Ftot`, `Ftot2`, `FtotPopX`, `FtotPopX2` |
| `eq:Rsw` ⟹ `totR1` | `Fsw_subset_Ftot`, `Fsw2_subset_Ftot2`, … |
| The crossing step, eq. `eq:swcrossing` | `Ftot_fst_mem` and its analogues |
| `Φ_λ(F_sw) = F_joint`, eq. `eq:imagemax` | `mixOf_image_of_crossing` + instances |
| Individual-level exclusions `ILsep1`; `ILsep2` (three lines) | `Separable`; `Separable2` |
| Population-level exclusions `sep1`; `sep2`, `sep2K` | `SepPop`; `Sep2`, `Sep2K` |
| `ILsep` ⟹ population-level | `FjointX_subset_FpopX`, `FjointX2_subset_FpopX2` |
| Determinism `A^M = A^Y = A` | `xobs` / `xobs2` read the diagonal |
| Event probabilities, Fréchet and union bounds | `prob`, `prob_and_ge`, `prob_le_add` (`Basic.lean`) |
| Single-world independence `eq:SWI`; `eq:SW2` | `SWI`; `SW2` (and `ML2`, `M(a, l) ⫫ L(a)`, no longer part of it) |
| Independent blocks, conditionally independent outcomes | `blockLaw`, `cpl`, `bern` (`Independence.lean`) |

Index order: the draft writes `Y(a^M, a^Y, m)`; `XRT.Y` takes `aY aM m`, the
other order.  The field docstrings say which argument is which.

## How the proofs go

**Theorem 1, fully-joint tier** is the only place where real work happens.
Write `X = M(a')`, `U = Y(a', X)`, `Z = M(a)`, `W = Y(a, Z)`.  Consistency
identifies the law of `(X, U)` from arm `a'` and the law of `(Z, W)` from arm
`a`; nothing ties them.  Both `NDE(0)` and `NDE(1)` reduce to the single
quantity `Pr{Y(a, M(a')) = 1}` plus an identified term (`cw_self`), whose
extremes are a minimum-overlap problem over couplings of the two arms
(`CrossWorld.lean`).  *Validity* (`Programs.lean`) is six weak-duality
certificates, each a pointwise inequality between coefficient vectors.
*Attainment* (`Witness.lean`) is one northwest-corner transportation plan per
bound, whose single row/column ordering works in all three branches of the
three-term maximum (`wS_eq`, `max_add_max`).

**The weaker randomization tiers** (Theorems 1 and 3) are the argument of
Section `app:elim`.  Total randomization ties only the natural-value cells,
which are the observed-data cells, so each arm-conditional law satisfies the
other arm's observed-data equation too (`Ftot_fst_mem`).  The rest is convexity,
factored out once as `mixOf_image_of_crossing` in `Basic.lean`.  Partial-joint
randomization implies total randomization (`Fsw_subset_Ftot`), so it needs no
separate argument; the older direct proofs for it are kept.

**Result 2 and Result 5** are changes of variables: under the individual-level
exclusions the `SDE` and `NDE` coefficient vectors coincide
(`sdeCoeff_eq_ndeCoeff`, `sdeCoeff2_eq_ndeCoeff2`), and `red` / `sec` identify
the two programs.  In Setting II this forces the diagonal `a = a'' = a_l`.

**Attainment in Setting II** (`Coupling.lean`, `Setting2/Witness.lean`) needs a
coupling of the four-cell law of `K(1-b)` with the eight-cell law of
`(K(b), Y(b))` that puts as little mass as possible on `{K(1-b) = K(b), Y(b) = w}`.
The two-cell northwest-corner trick of Setting I does not extend: no fixed
ordering of four row blocks and four column blocks works for every law.
`exists_plan` proves the general labelled transportation lemma instead.  Every
label's Fréchet limit `K_x + C_x - T` is attained at once, by a greedy argument
over columns that is the deficiency form of Hall's condition: only singleton
label sets can be deficient.  `lift2` then turns the coupling into a response-type
law, setting the free coordinate `Y(b, K(1-b))` off `{K(1-b) = K(b)}` to whichever
value pushes the cross-world probability towards the end being attained.

**Theorem 3 and Result 5 with unequal indices, and the path-specific indirect effects**
(`Hall.lean`, `Setting2/Transport.lean`, `Setting2/Theorem3.lean`, `Setting2/PathEffects/`).  Neither term of the effect is
identified, so the two are bounded together.  Given the cells a subject shows in the two
arms, the other coordinates are free, so the extremes are those of a transport problem
between the arms, with an integer cost.  Each printed formula is a list of linear forms.
Lean's kernel checks that each lies below the cost, and that raising any of them by one on
a set of cells stays below another of them.  Hall's theorem for real masses
(`exists_coupling`) then shows that the largest one is attained.

**Theorems 2 and 4** are the sandwich of Sections `app:align_pop` and
`app:align_II_pop`.  The population-level exclusions constrain the population
law, so they are imposed on the `π`-mixture of the arms.  The diagonal term of
`SDE` is identified (`xcw_diag`, `xcw2_diag`); the off-diagonal term is a sum
over the cells of the partition generated by `M` (two cells) or by `K = (L, M)`
(four cells), and each summand is bounded by a Fréchet inequality in the
cell's probability, which `sep1` / `sep2K` tie to one arm, and the outcome's
marginal, which `sep1` / the third line of `sep2` tie to the other
(`xcw_ge`, `xcw_le`, `xcw2_ge`, `xcw2_le`).  The limits are taken branch by
branch, so the "at most one branch is positive" collapse is not needed.  In
Setting I the outer interval is exactly `[cwMin, cwMax]` of Theorem 1, and the
individual-level witnesses are feasible under the population-level exclusions,
which closes the sandwich.  In Setting II the outer interval is the
min-overlap interval, and the witnesses of `Setting2/Witness.lean` close it.

The proof shows `sep2K` doing all the work that `sep2` cannot: the first two
lines of `sep2` are never used.

## Numerical cross-check

`SeparableBounds/Example.lean` fixes one observed law and asserts the bounds it
yields.  The same law run through `causaloptim`'s `bounds_function` returns
`[-0.6, 0.4]` for `NDE(0)` and `[-0.7, 0.3]` for `NDE(1)`; the Lean `example`s
assert exactly those numbers, under fully-joint and total randomization, and for
`SDE(0)` under both forms of the exclusions.

## Building

```sh
lake exe cache get   # fetch the Mathlib build cache
lake build
lake env lean scripts/Audit.lean        # axioms used by every declaration
```

To build the website in `_site/` and read it at <http://localhost:8000>:

```sh
python3 scripts/site.py "$(lake query :literateHtml)" _site
python3 scripts/check_links.py _site
python3 -m http.server 8000 --directory _site
```

`lake query :literateHtml` is [Verso](https://github.com/leanprover/verso)'s literate
output.  `scripts/site.py` adds tables, links and paper equation numbers, and removes
repeated markup from the proof states.  The equation numbers come from
`web/labels.json` and the list at the end of `SeparableBounds/Guide.lean`; update both
if the paper's numbering changes.

Pinned to Lean `v4.31.0` and the matching Mathlib release.

Pushing to `main` runs `.github/workflows/site.yml`, which builds the library, runs
the axiom audit, and publishes the website.  Before the first push, set *Settings →
Pages → Source* to *GitHub Actions*.

## License

Released under the [Apache License 2.0](LICENSE).
