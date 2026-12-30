import SeparableBounds.Setting2.ResponseTypes
import SeparableBounds.Setting2.Separable
import SeparableBounds.Setting2.Population
import SeparableBounds.Setting2.Witness
import SeparableBounds.Setting2.Gabriel
import SeparableBounds.Setting2.Transport
import SeparableBounds.Setting2.Theorem3
import SeparableBounds.Setting2.PathEffects
import SeparableBounds.Setting2.PathEffects.ThroughL
import SeparableBounds.Setting2.PathEffects.ThroughM
import SeparableBounds.Setting2.PathEffects.ThroughBoth
import SeparableBounds.Setting2.Sep2KNeeded
import SeparableBounds.Setting2.Frechet
import SeparableBounds.Setting2.Result3Sharpness
import SeparableBounds.Setting2.Indirect
import SeparableBounds.Setting2.Identification

/-!
# Setting II: two measured mediators

In Setting II a binary variable `L` is measured between `A` and `M`.  It can be
read as a first mediator, or as a confounder of `M` and `Y` that `A` affects.  The
ordering `A, L, M, Y` is known.

The arguments follow Setting I with the pair `K = (L, M)` in the role of the mediator,
which has four values instead of two.  Four things are different:

* **Alignment pins the indices.**  The expanded model has a single `L`, so
  `SDE(a_m, a_l)` matches `NDE(a_l, a_m, a_l)` and no other member of the family
  (`sdeCoeff2_eq_ndeCoeff2`).
* **The population-level exclusions need a joint condition.**  Restricting the margins of
  `L` and `M` separately, `sep2`, is not enough for Theorem 4.  It also needs `sep2K`, on
  the pair (`thm4_needs_sep2K`).
* **The attaining laws need a new construction.**  The ordering trick of Setting I does not
  extend to four cells, so attainment uses the coupling lemma `exists_plan`.
* **Unequal indices need both terms at once.**  When `a`, `a'`, `a''` are not all equal,
  neither term of `NDE(a, a', a'')` is identified.  The two are bounded together, as a
  transport problem between the arms (`transport_isLeast`).

The pages under this one are, in order:

* `SeparableBounds.Setting2.ResponseTypes`: the program, and the randomization half of
  Theorem 3;
* `SeparableBounds.Setting2.Separable`: Result 5;
* `SeparableBounds.Setting2.Population`: Theorem 4, validity;
* `SeparableBounds.Setting2.Witness`: Theorem 4, and Theorem 3 and Result 5 at equal
  indices, sharpness;
* `SeparableBounds.Setting2.Gabriel`: the same with the printed bounds;
* `SeparableBounds.Setting2.Transport`: sharp bounds as a transport problem;
* `SeparableBounds.Setting2.Theorem3`: Theorem 3 and Result 5 for every index;
* `SeparableBounds.Setting2.PathEffects`: the path-specific indirect effects, for every
  index;
* `SeparableBounds.Setting2.Sep2KNeeded`: why Theorem 4 needs `sep2K`;
* `SeparableBounds.Setting2.Frechet`: Results 3 and 4;
* `SeparableBounds.Setting2.Result3Sharpness`: Result 3 is not sharp;
* `SeparableBounds.Setting2.Indirect`: total and separable indirect effects;
* `SeparableBounds.Setting2.Identification`: point identification.
-/
