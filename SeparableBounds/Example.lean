import SeparableBounds.Randomization
import SeparableBounds.Theorem2

/-!
# A worked numerical example

A single observed law, checked against the numbers that `causaloptim` returns for
the same law, as an end-to-end check that the transcription of the Sjölander
expressions into `sjLB` / `sjUB` is faithful.  With

| `a` | `Pr(M=0,Y=0)` | `Pr(M=0,Y=1)` | `Pr(M=1,Y=0)` | `Pr(M=1,Y=1)` |
|---|---|---|---|---|
| 0 | 1/10 | 1/10 | 3/10 | 5/10 |
| 1 | 6/10 | 1/10 | 1/10 | 2/10 |

`causaloptim`'s `bounds_function` for the graph `A → M → Y`, `A → Y`,
`Ur → {M, Y}` returns `[-0.6, 0.4]` for `NDE(0)` and `[-0.7, 0.3]` for `NDE(1)`,
which is what the four `example`s below assert.
-/

namespace SeparableBounds

/-- The observed law of the table above. -/
noncomputable def egP : Bool → Bool → Bool → ℝ := fun a m y =>
  if a = 𝟘 then
    (if m = 𝟘 then (if y = 𝟘 then 1/10 else 1/10) else (if y = 𝟘 then 3/10 else 5/10))
  else
    (if m = 𝟘 then (if y = 𝟘 then 6/10 else 1/10) else (if y = 𝟘 then 1/10 else 2/10))

lemma egP_isObs : IsObs egP := by
  constructor
  · intro a m y; cases a <;> cases m <;> cases y <;> norm_num [egP]
  · intro a; cases a <;> simp [egP] <;> norm_num

example : sjLB egP 𝟘 = -3/5 := by norm_num [sjLB, egP, max_def]
example : sjUB egP 𝟘 = 2/5 := by norm_num [sjUB, egP, min_def]
example : sjLB egP 𝟙 = -7/10 := by norm_num [sjLB, egP, max_def]
example : sjUB egP 𝟙 = 3/10 := by norm_num [sjUB, egP, min_def]

/-- The sharp bounds on `NDE(0)` for this observed law, as an interval. -/
example : IsLeast {t | ∃ q ∈ Fjoint egP, nde 𝟘 q = t} (-3/5)
    ∧ IsGreatest {t | ∃ q ∈ Fjoint egP, nde 𝟘 q = t} (2/5) := by
  refine ⟨?_, ?_⟩
  · have h := thm1_isLeast egP_isObs 𝟘
    rwa [show sjLB egP 𝟘 = -3/5 by norm_num [sjLB, egP, max_def]] at h
  · have h := thm1_isGreatest egP_isObs 𝟘
    rwa [show sjUB egP 𝟘 = 2/5 by norm_num [sjUB, egP, min_def]] at h

/-- The same interval bounds `SDE(0)` in the expanded model of Setting Ib,
under the individual-level exclusions (Result 2). -/
example : IsLeast {t | ∃ Q ∈ FjointX egP, sde 𝟘 Q = t} (-3/5)
    ∧ IsGreatest {t | ∃ Q ∈ FjointX egP, sde 𝟘 Q = t} (2/5) := by
  refine ⟨?_, ?_⟩
  · have h := res2_isLeast egP_isObs 𝟘
    rwa [show sjLB egP 𝟘 = -3/5 by norm_num [sjLB, egP, max_def]] at h
  · have h := res2_isGreatest egP_isObs 𝟘
    rwa [show sjUB egP 𝟘 = 2/5 by norm_num [sjUB, egP, min_def]] at h

/-- And the same interval bounds `NDE(0)` under total randomization, at every
allocation ratio -- here `π = 1/3`. -/
example : IsLeast {t | ∃ qq ∈ Ftot egP, nde 𝟘 (mix (1/3) qq) = t} (-3/5) := by
  have h := thm1_tot_isLeast egP_isObs 𝟘 (lam := 1/3) (by norm_num)
  rwa [show sjLB egP 𝟘 = -3/5 by norm_num [sjLB, egP, max_def]] at h

/-- And `SDE(0)` under the population-level exclusions with total randomization
(Theorem 2). -/
example : IsGreatest {t | ∃ QQ ∈ FtotPopX egP (1/3), sde 𝟘 (mixX (1/3) QQ) = t} (2/5) := by
  have h := thm2_tot_isGreatest egP_isObs 𝟘 (lam := 1/3) (by norm_num)
  rwa [show sjUB egP 𝟘 = 2/5 by norm_num [sjUB, egP, min_def]] at h

end SeparableBounds
