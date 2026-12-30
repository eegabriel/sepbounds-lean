import SeparableBounds.Setting2.PathEffects

/-!
# Indirect effects through both `L` and `M`

The Gabriel et al. (2023) bounds on `NIE_LM(a, a', a'')`, their `NIE₁₂-aa'a''`, are sharp for
every `(a, a', a'')`: `nieLM_isLeast` and `nieLM_isGreatest`, and `nieLM_sw_…` and `nieLM_tot_…` under
the weaker randomization assumptions.

The formulas are transcribed from
<https://sachsmc.github.io/twomediatorbounds/bounds-lookup.html>, with `p_{y m₁ m₂·x}`
written `p x m₁ m₂ y`.  The method is described in `SeparableBounds.Setting2.Transport`.
-/

namespace SeparableBounds
namespace Setting2

open Finset

variable {p : Bool → Bool → Bool → Bool → ℝ}

/-! ## `NIE_LM(0, 0, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_LM(0, 0, 0)`, their `NIE₁₂-000`. -/
def nieLM000LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM000LB`. -/
def br_nieLM000LB : List Branch := [
  ⟨0, [0, -1, 0, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [1, 0, 1, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 0, 1, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieLM000LB : Cert (H ⟨𝟘, 𝟘, 𝟘, 𝟙⟩ ⟨𝟘, 𝟘, 𝟘, 𝟘⟩) br_nieLM000LB = true := by
  decide +kernel

theorem nieLM000_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieLM 𝟘 𝟘 𝟘 q = t} (nieLM000LB p) := by
  simp only [nieLM_eq_total]
  exact least_of_cert hp (by simp [br_nieLM000LB]) cert_nieLM000LB (by rw [br_nieLM000LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_LM(0, 0, 0)`, their `NIE₁₂-000`. -/
def nieLM000UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM000UB`, with signs reversed. -/
def br_nieLM000UB : List Branch := [
  ⟨-1, [0, 0, 0, 0, -1, 0, -1, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, 0, -1, 0, -1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, [-1, 0, -1, 0, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieLM000UB : Cert (H ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ ⟨𝟘, 𝟘, 𝟘, 𝟙⟩) br_nieLM000UB = true := by
  decide +kernel

theorem nieLM000_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieLM 𝟘 𝟘 𝟘 q = t} (nieLM000UB p) := by
  simp only [nieLM_eq_total]
  exact greatest_of_cert hp (by simp [br_nieLM000UB]) cert_nieLM000UB (by rw [br_nieLM000UB]; match_branches hp)

/-! ## `NIE_LM(0, 0, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_LM(0, 0, 1)`, their `NIE₁₂-001`. -/
def nieLM001LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -1 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -1 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    -1 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙]

/-- Coefficients of `nieLM001LB`. -/
def br_nieLM001LB : List Branch := [
  ⟨0, [0, -1, -1, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨0, [0, -1, -1, 0, 0, -1, -1, 0], [-1, -1, 0, 0, -1, -1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, -1, -1, 0], [-1, -1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [1, 0, 0, 1, 0, 1, 1, 0], [0, 0, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, -1, -1, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, 0, 0, -1, 0, -1, -1, 0], [0, 0, 1, 1, 1, 1, 0, 0]⟩,
  ⟨-1, [1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 0, 0]⟩,
  ⟨-1, [-1, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [0, 1, 1, 0, 0, 1, 1, 0], [1, 1, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 1, 1, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieLM001LB : Cert (H ⟨𝟘, 𝟘, 𝟙, 𝟙⟩ ⟨𝟘, 𝟘, 𝟙, 𝟘⟩) (trivialBranch :: br_nieLM001LB) = true := by
  decide +kernel

theorem nieLM001_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieLM 𝟘 𝟘 𝟙 q = t} (nieLM001LB p) := by
  simp only [nieLM_eq_total]
  refine least_of_cert_trivial hp cert_nieLM001LB (by rw [br_nieLM001LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘
          + p 𝟙 𝟙 𝟘 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_LM(0, 0, 1)`, their `NIE₁₂-001`. -/
def nieLM001UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    1 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    1 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    1 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    1 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙]

/-- Coefficients of `nieLM001UB`, with signs reversed. -/
def br_nieLM001UB : List Branch := [
  ⟨-2, [1, 0, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 0, 0]⟩,
  ⟨-1, [0, -1, -1, 0, 0, -1, -1, 0], [1, 1, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, -1, -1, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 0, 1, 0, 1, 1, 0], [0, 0, 1, 1, 1, 1, 0, 0]⟩,
  ⟨-1, [0, -1, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 1, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, 0, 0, -1, 0, -1, -1, 0], [0, 0, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, -1, -1, 0], [0, 0, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 1, 1, 0, 0, 1, 1, 0], [-1, -1, 0, 0, -1, -1, 0, 0]⟩,
  ⟨0, [-1, 0, 0, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 1, 1, 0], [-1, -1, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieLM001UB : Cert (H ⟨𝟘, 𝟘, 𝟙, 𝟘⟩ ⟨𝟘, 𝟘, 𝟙, 𝟙⟩) (trivialBranch :: br_nieLM001UB) = true := by
  decide +kernel

theorem nieLM001_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieLM 𝟘 𝟘 𝟙 q = t} (nieLM001UB p) := by
  simp only [nieLM_eq_total]
  refine greatest_of_cert_trivial hp cert_nieLM001UB (by rw [br_nieLM001UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
          - p 𝟙 𝟙 𝟘 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_LM(0, 1, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_LM(0, 1, 0)`, their `NIE₁₂-010`. -/
def nieLM010LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM010LB`. -/
def br_nieLM010LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieLM010LB : Cert (H ⟨𝟘, 𝟙, 𝟘, 𝟙⟩ ⟨𝟘, 𝟙, 𝟘, 𝟘⟩) (trivialBranch :: br_nieLM010LB) = true := by
  decide +kernel

theorem nieLM010_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieLM 𝟘 𝟙 𝟘 q = t} (nieLM010LB p) := by
  simp only [nieLM_eq_total]
  refine least_of_cert_trivial hp cert_nieLM010LB (by rw [br_nieLM010LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_LM(0, 1, 0)`, their `NIE₁₂-010`. -/
def nieLM010UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM010UB`, with signs reversed. -/
def br_nieLM010UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieLM010UB : Cert (H ⟨𝟘, 𝟙, 𝟘, 𝟘⟩ ⟨𝟘, 𝟙, 𝟘, 𝟙⟩) (trivialBranch :: br_nieLM010UB) = true := by
  decide +kernel

theorem nieLM010_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieLM 𝟘 𝟙 𝟘 q = t} (nieLM010UB p) := by
  simp only [nieLM_eq_total]
  refine greatest_of_cert_trivial hp cert_nieLM010UB (by rw [br_nieLM010UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_LM(0, 1, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_LM(0, 1, 1)`, their `NIE₁₂-011`. -/
def nieLM011LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM011LB`. -/
def br_nieLM011LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieLM011LB : Cert (H ⟨𝟘, 𝟙, 𝟙, 𝟙⟩ ⟨𝟘, 𝟙, 𝟙, 𝟘⟩) (trivialBranch :: br_nieLM011LB) = true := by
  decide +kernel

theorem nieLM011_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieLM 𝟘 𝟙 𝟙 q = t} (nieLM011LB p) := by
  simp only [nieLM_eq_total]
  refine least_of_cert_trivial hp cert_nieLM011LB (by rw [br_nieLM011LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_LM(0, 1, 1)`, their `NIE₁₂-011`. -/
def nieLM011UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM011UB`, with signs reversed. -/
def br_nieLM011UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieLM011UB : Cert (H ⟨𝟘, 𝟙, 𝟙, 𝟘⟩ ⟨𝟘, 𝟙, 𝟙, 𝟙⟩) (trivialBranch :: br_nieLM011UB) = true := by
  decide +kernel

theorem nieLM011_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieLM 𝟘 𝟙 𝟙 q = t} (nieLM011UB p) := by
  simp only [nieLM_eq_total]
  refine greatest_of_cert_trivial hp cert_nieLM011UB (by rw [br_nieLM011UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_LM(1, 0, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_LM(1, 0, 0)`, their `NIE₁₂-100`. -/
def nieLM100LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM100LB`. -/
def br_nieLM100LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieLM100LB : Cert (H ⟨𝟙, 𝟘, 𝟘, 𝟙⟩ ⟨𝟙, 𝟘, 𝟘, 𝟘⟩) (trivialBranch :: br_nieLM100LB) = true := by
  decide +kernel

theorem nieLM100_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieLM 𝟙 𝟘 𝟘 q = t} (nieLM100LB p) := by
  simp only [nieLM_eq_total]
  refine least_of_cert_trivial hp cert_nieLM100LB (by rw [br_nieLM100LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_LM(1, 0, 0)`, their `NIE₁₂-100`. -/
def nieLM100UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM100UB`, with signs reversed. -/
def br_nieLM100UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieLM100UB : Cert (H ⟨𝟙, 𝟘, 𝟘, 𝟘⟩ ⟨𝟙, 𝟘, 𝟘, 𝟙⟩) (trivialBranch :: br_nieLM100UB) = true := by
  decide +kernel

theorem nieLM100_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieLM 𝟙 𝟘 𝟘 q = t} (nieLM100UB p) := by
  simp only [nieLM_eq_total]
  refine greatest_of_cert_trivial hp cert_nieLM100UB (by rw [br_nieLM100UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_LM(1, 0, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_LM(1, 0, 1)`, their `NIE₁₂-101`. -/
def nieLM101LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM101LB`. -/
def br_nieLM101LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieLM101LB : Cert (H ⟨𝟙, 𝟘, 𝟙, 𝟙⟩ ⟨𝟙, 𝟘, 𝟙, 𝟘⟩) (trivialBranch :: br_nieLM101LB) = true := by
  decide +kernel

theorem nieLM101_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieLM 𝟙 𝟘 𝟙 q = t} (nieLM101LB p) := by
  simp only [nieLM_eq_total]
  refine least_of_cert_trivial hp cert_nieLM101LB (by rw [br_nieLM101LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_LM(1, 0, 1)`, their `NIE₁₂-101`. -/
def nieLM101UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM101UB`, with signs reversed. -/
def br_nieLM101UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieLM101UB : Cert (H ⟨𝟙, 𝟘, 𝟙, 𝟘⟩ ⟨𝟙, 𝟘, 𝟙, 𝟙⟩) (trivialBranch :: br_nieLM101UB) = true := by
  decide +kernel

theorem nieLM101_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieLM 𝟙 𝟘 𝟙 q = t} (nieLM101UB p) := by
  simp only [nieLM_eq_total]
  refine greatest_of_cert_trivial hp cert_nieLM101UB (by rw [br_nieLM101UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_LM(1, 1, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_LM(1, 1, 0)`, their `NIE₁₂-110`. -/
def nieLM110LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -1 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙
      + p 𝟙 𝟙 𝟙 𝟘,
    -1 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙
      + p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙
      + p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟙 𝟙,
    -1 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘]

/-- Coefficients of `nieLM110LB`. -/
def br_nieLM110LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [-1, 0, 0, -1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨0, [0, 0, -1, -1, -1, -1, 0, 0], [-1, 0, 0, -1, 0, -1, -1, 0]⟩,
  ⟨0, [0, 0, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, -1, -1, 0]⟩,
  ⟨-1, [-1, -1, 0, 0, -1, -1, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0]⟩,
  ⟨-1, [-1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 1, 1, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 1, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 1, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, -1, -1, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 1, 0, 0], [0, -1, -1, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [1, 1, 0, 0, 1, 1, 0, 0], [0, -1, -1, 0, 0, -1, -1, 0]⟩,
  ⟨-1, [1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, -1, 0]⟩]

lemma cert_nieLM110LB : Cert (H ⟨𝟙, 𝟙, 𝟘, 𝟙⟩ ⟨𝟙, 𝟙, 𝟘, 𝟘⟩) (trivialBranch :: br_nieLM110LB) = true := by
  decide +kernel

theorem nieLM110_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieLM 𝟙 𝟙 𝟘 q = t} (nieLM110LB p) := by
  simp only [nieLM_eq_total]
  refine least_of_cert_trivial hp cert_nieLM110LB (by rw [br_nieLM110LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_LM(1, 1, 0)`, their `NIE₁₂-110`. -/
def nieLM110UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙
      - p 𝟙 𝟘 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟙 𝟘,
    1 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘,
    1 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙
      + p 𝟙 𝟙 𝟙 𝟘,
    1 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟙 𝟘]

/-- Coefficients of `nieLM110UB`, with signs reversed. -/
def br_nieLM110UB : List Branch := [
  ⟨-2, [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 1, 1, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, -1, -1, -1, -1, 0, 0], [1, 0, 0, 1, 0, 1, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, -1, -1, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 1, 1, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 1, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0]⟩,
  ⟨0, [-1, -1, 0, 0, -1, -1, 0, 0], [0, -1, -1, 0, 0, -1, -1, 0]⟩,
  ⟨-1, [0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, -1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [0, -1, -1, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 1, 1, 1, 1, 0, 0], [-1, 0, 0, -1, 0, -1, -1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 1, 0, 0], [-1, 0, 0, -1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, 0, -1, -1, 0]⟩]

lemma cert_nieLM110UB : Cert (H ⟨𝟙, 𝟙, 𝟘, 𝟘⟩ ⟨𝟙, 𝟙, 𝟘, 𝟙⟩) (trivialBranch :: br_nieLM110UB) = true := by
  decide +kernel

theorem nieLM110_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieLM 𝟙 𝟙 𝟘 q = t} (nieLM110UB p) := by
  simp only [nieLM_eq_total]
  refine greatest_of_cert_trivial hp cert_nieLM110UB (by rw [br_nieLM110UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟙
          - p 𝟙 𝟙 𝟙 𝟘, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟙 𝟘, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_LM(1, 1, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_LM(1, 1, 1)`, their `NIE₁₂-111`. -/
def nieLM111LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘,
    -p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘]

/-- Coefficients of `nieLM111LB`. -/
def br_nieLM111LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, 0, -1, 0, 0, 0, 0, 0]⟩,
  ⟨0, [0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, -1, 0, -1, 0, -1, 0]⟩,
  ⟨-1, [1, 1, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, -1, 0]⟩]

lemma cert_nieLM111LB : Cert (H ⟨𝟙, 𝟙, 𝟙, 𝟙⟩ ⟨𝟙, 𝟙, 𝟙, 𝟘⟩) br_nieLM111LB = true := by
  decide +kernel

theorem nieLM111_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieLM 𝟙 𝟙 𝟙 q = t} (nieLM111LB p) := by
  simp only [nieLM_eq_total]
  exact least_of_cert hp (by simp [br_nieLM111LB]) cert_nieLM111LB (by rw [br_nieLM111LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_LM(1, 1, 1)`, their `NIE₁₂-111`. -/
def nieLM111UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieLM111UB`, with signs reversed. -/
def br_nieLM111UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [0, -1, 0, -1, 0, 0, 0, 0]⟩]

lemma cert_nieLM111UB : Cert (H ⟨𝟙, 𝟙, 𝟙, 𝟘⟩ ⟨𝟙, 𝟙, 𝟙, 𝟙⟩) br_nieLM111UB = true := by
  decide +kernel

theorem nieLM111_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieLM 𝟙 𝟙 𝟙 q = t} (nieLM111UB p) := by
  simp only [nieLM_eq_total]
  exact greatest_of_cert hp (by simp [br_nieLM111UB]) cert_nieLM111UB (by rw [br_nieLM111UB]; match_branches hp)

/-! ## Every index triple -/

/-- The Gabriel et al. (2023) lower bound on `NIE_LM(a, a', a'')`. -/
def nieLMLB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → Bool → Bool → ℝ
  | 𝟘, 𝟘, 𝟘 => nieLM000LB p
  | 𝟘, 𝟘, 𝟙 => nieLM001LB p
  | 𝟘, 𝟙, 𝟘 => nieLM010LB p
  | 𝟘, 𝟙, 𝟙 => nieLM011LB p
  | 𝟙, 𝟘, 𝟘 => nieLM100LB p
  | 𝟙, 𝟘, 𝟙 => nieLM101LB p
  | 𝟙, 𝟙, 𝟘 => nieLM110LB p
  | 𝟙, 𝟙, 𝟙 => nieLM111LB p

/-- The Gabriel et al. (2023) upper bound on `NIE_LM(a, a', a'')`. -/
def nieLMUB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → Bool → Bool → ℝ
  | 𝟘, 𝟘, 𝟘 => nieLM000UB p
  | 𝟘, 𝟘, 𝟙 => nieLM001UB p
  | 𝟘, 𝟙, 𝟘 => nieLM010UB p
  | 𝟘, 𝟙, 𝟙 => nieLM011UB p
  | 𝟙, 𝟘, 𝟘 => nieLM100UB p
  | 𝟙, 𝟘, 𝟙 => nieLM101UB p
  | 𝟙, 𝟙, 𝟘 => nieLM110UB p
  | 𝟙, 𝟙, 𝟙 => nieLM111UB p

/-- **Sharp lower bound on `NIE_LM(a, a', a'')`**, for every `(a, a', a'')`, under
fully-joint randomization and consistency. -/
theorem nieLM_isLeast (hp : IsObs2 p) (a a' a'' : Bool) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieLM a a' a'' q = t} (nieLMLB p a a' a'') := by
  cases a <;> cases a' <;> cases a''
  · exact nieLM000_isLeast hp
  · exact nieLM001_isLeast hp
  · exact nieLM010_isLeast hp
  · exact nieLM011_isLeast hp
  · exact nieLM100_isLeast hp
  · exact nieLM101_isLeast hp
  · exact nieLM110_isLeast hp
  · exact nieLM111_isLeast hp

/-- **Sharp upper bound on `NIE_LM(a, a', a'')`**, for every `(a, a', a'')`, under
fully-joint randomization and consistency. -/
theorem nieLM_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieLM a a' a'' q = t} (nieLMUB p a a' a'') := by
  cases a <;> cases a' <;> cases a''
  · exact nieLM000_isGreatest hp
  · exact nieLM001_isGreatest hp
  · exact nieLM010_isGreatest hp
  · exact nieLM011_isGreatest hp
  · exact nieLM100_isGreatest hp
  · exact nieLM101_isGreatest hp
  · exact nieLM110_isGreatest hp
  · exact nieLM111_isGreatest hp

/-- **Sharp lower bound on `NIE_LM(a, a', a'')`** under partial-joint randomization `eq:Rsw2`,
for every allocation ratio. -/
theorem nieLM_sw_isLeast (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Fsw2 p, nieLM a a' a'' (mix2 lam qq) = t} (nieLMLB p a a' a'') := by
  rw [sw2_values_eq (nieLM a a' a'') hlam]; exact nieLM_isLeast hp a a' a''

/-- **Sharp upper bound on `NIE_LM(a, a', a'')`** under partial-joint randomization `eq:Rsw2`,
for every allocation ratio. -/
theorem nieLM_sw_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Fsw2 p, nieLM a a' a'' (mix2 lam qq) = t} (nieLMUB p a a' a'') := by
  rw [sw2_values_eq (nieLM a a' a'') hlam]; exact nieLM_isGreatest hp a a' a''

/-- **Sharp lower bound on `NIE_LM(a, a', a'')`** under total randomization `totR2`,
for every allocation ratio. -/
theorem nieLM_tot_isLeast (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Ftot2 p, nieLM a a' a'' (mix2 lam qq) = t} (nieLMLB p a a' a'') := by
  rw [tot2_values_eq (nieLM a a' a'') hlam]; exact nieLM_isLeast hp a a' a''

/-- **Sharp upper bound on `NIE_LM(a, a', a'')`** under total randomization `totR2`,
for every allocation ratio. -/
theorem nieLM_tot_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Ftot2 p, nieLM a a' a'' (mix2 lam qq) = t} (nieLMUB p a a' a'') := by
  rw [tot2_values_eq (nieLM a a' a'') hlam]; exact nieLM_isGreatest hp a a' a''

end Setting2
end SeparableBounds
