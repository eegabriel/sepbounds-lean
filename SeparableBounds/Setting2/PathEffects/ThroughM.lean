import SeparableBounds.Setting2.PathEffects

/-!
# Indirect effects through `M` only

The Gabriel et al. (2023) bounds on `NIE_M(a, a', a'')`, their `NIE₂-aa'a''`, are sharp for
every `(a, a', a'')`: `nieM_isLeast` and `nieM_isGreatest`, and `nieM_sw_…` and `nieM_tot_…` under
the weaker randomization assumptions.

The formulas are transcribed from
<https://sachsmc.github.io/twomediatorbounds/bounds-lookup.html>, with `p_{y m₁ m₂·x}`
written `p x m₁ m₂ y`.  The method is described in `SeparableBounds.Setting2.Transport`.
-/

namespace SeparableBounds
namespace Setting2

open Finset

variable {p : Bool → Bool → Bool → Bool → ℝ}

/-! ## `NIE_M(0, 0, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_M(0, 0, 0)`, their `NIE₂-000`. -/
def nieM000LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙]

/-- Coefficients of `nieM000LB`. -/
def br_nieM000LB : List Branch := [
  ⟨0, [0, -1, 0, -1, 0, -1, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [1, 0, 1, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 1, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 0, 1, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 0, 1, 0, 1, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM000LB : Cert (H ⟨𝟘, 𝟘, 𝟙, 𝟘⟩ ⟨𝟘, 𝟘, 𝟘, 𝟘⟩) br_nieM000LB = true := by
  decide +kernel

theorem nieM000_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieM 𝟘 𝟘 𝟘 q = t} (nieM000LB p) := by
  simp only [nieM_eq_total]
  exact least_of_cert hp (by simp [br_nieM000LB]) cert_nieM000LB (by rw [br_nieM000LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_M(0, 0, 0)`, their `NIE₂-000`. -/
def nieM000UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙]

/-- Coefficients of `nieM000UB`, with signs reversed. -/
def br_nieM000UB : List Branch := [
  ⟨-1, [0, 0, -1, 0, -1, 0, -1, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, [-1, 0, -1, 0, -1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, 0, -1, 0, 0, 0, -1, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-1, [-1, 0, 0, 0, -1, 0, -1, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, 0, -1, 0, -1, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩]

lemma cert_nieM000UB : Cert (H ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ ⟨𝟘, 𝟘, 𝟙, 𝟘⟩) br_nieM000UB = true := by
  decide +kernel

theorem nieM000_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieM 𝟘 𝟘 𝟘 q = t} (nieM000UB p) := by
  simp only [nieM_eq_total]
  exact greatest_of_cert hp (by simp [br_nieM000UB]) cert_nieM000UB (by rw [br_nieM000UB]; match_branches hp)

/-! ## `NIE_M(0, 0, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_M(0, 0, 1)`, their `NIE₂-001`. -/
def nieM001LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙,
    -p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -1 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙,
    -1 + p 𝟘 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙]

/-- Coefficients of `nieM001LB`. -/
def br_nieM001LB : List Branch := [
  ⟨0, [0, -1, -1, 0, 0, -1, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨0, [0, -1, -1, 0, 0, -1, -1, 0], [-1, -1, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [1, 0, 0, 0, 0, 0, 1, 0], [0, 0, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, -1, 0, 0, 0, -1, -1, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 0, 0]⟩,
  ⟨-2, [0, 1, 1, 0, 1, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [0, 1, 1, 0, 0, 1, 1, 0], [1, 1, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 0, 0], [-1, -1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 0, 0, 1, 1, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, 0, 0]⟩]

lemma cert_nieM001LB : Cert (H ⟨𝟘, 𝟘, 𝟙, 𝟙⟩ ⟨𝟘, 𝟘, 𝟘, 𝟙⟩) (trivialBranch :: br_nieM001LB) = true := by
  decide +kernel

theorem nieM001_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieM 𝟘 𝟘 𝟙 q = t} (nieM001LB p) := by
  simp only [nieM_eq_total]
  refine least_of_cert_trivial hp cert_nieM001LB (by rw [br_nieM001LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘
          + p 𝟙 𝟙 𝟘 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_M(0, 0, 1)`, their `NIE₂-001`. -/
def nieM001UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    1 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙
      + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    1 - p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙,
    1 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    1 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙]

/-- Coefficients of `nieM001UB`, with signs reversed. -/
def br_nieM001UB : List Branch := [
  ⟨-1, [0, -1, -1, 0, 0, -1, -1, 0], [1, 1, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-1, [0, 0, -1, 0, 0, -1, -1, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, -1, -1, 0, 0, 0, -1, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [0, 1, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, 0, -1, -1, -1, -1, -1, 0], [0, 0, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, -1, 0], [0, 0, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 1, 1, 0, 0, 1, 1, 0], [-1, -1, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-2, [0, 1, 1, 1, 0, 1, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, 0, 0, -1, -1, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, 0, -1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 1, 0, 0], [-1, -1, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM001UB : Cert (H ⟨𝟘, 𝟘, 𝟘, 𝟙⟩ ⟨𝟘, 𝟘, 𝟙, 𝟙⟩) (trivialBranch :: br_nieM001UB) = true := by
  decide +kernel

theorem nieM001_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieM 𝟘 𝟘 𝟙 q = t} (nieM001UB p) := by
  simp only [nieM_eq_total]
  refine greatest_of_cert_trivial hp cert_nieM001UB (by rw [br_nieM001UB]; match_branches hp)
    ⟨1 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘
          - p 𝟙 𝟙 𝟘 𝟙, by simp, 1 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘
          + p 𝟙 𝟙 𝟘 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_M(0, 1, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_M(0, 1, 0)`, their `NIE₂-010`. -/
def nieM010LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙,
    -1]

/-- Coefficients of `nieM010LB`. -/
def br_nieM010LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, -1, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM010LB : Cert (H ⟨𝟘, 𝟙, 𝟙, 𝟘⟩ ⟨𝟘, 𝟙, 𝟘, 𝟘⟩) br_nieM010LB = true := by
  decide +kernel

theorem nieM010_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieM 𝟘 𝟙 𝟘 q = t} (nieM010LB p) := by
  simp only [nieM_eq_total]
  exact least_of_cert hp (by simp [br_nieM010LB]) cert_nieM010LB (by rw [br_nieM010LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_M(0, 1, 0)`, their `NIE₂-010`. -/
def nieM010UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    1]

/-- Coefficients of `nieM010UB`, with signs reversed. -/
def br_nieM010UB : List Branch := [
  ⟨-2, [1, 1, 0, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, -1, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, 0, -1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM010UB : Cert (H ⟨𝟘, 𝟙, 𝟘, 𝟘⟩ ⟨𝟘, 𝟙, 𝟙, 𝟘⟩) br_nieM010UB = true := by
  decide +kernel

theorem nieM010_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieM 𝟘 𝟙 𝟘 q = t} (nieM010UB p) := by
  simp only [nieM_eq_total]
  exact greatest_of_cert hp (by simp [br_nieM010UB]) cert_nieM010UB (by rw [br_nieM010UB]; match_branches hp)

/-! ## `NIE_M(0, 1, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_M(0, 1, 1)`, their `NIE₂-011`. -/
def nieM011LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙,
    -1]

/-- Coefficients of `nieM011LB`. -/
def br_nieM011LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, -1, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM011LB : Cert (H ⟨𝟘, 𝟙, 𝟙, 𝟙⟩ ⟨𝟘, 𝟙, 𝟘, 𝟙⟩) br_nieM011LB = true := by
  decide +kernel

theorem nieM011_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieM 𝟘 𝟙 𝟙 q = t} (nieM011LB p) := by
  simp only [nieM_eq_total]
  exact least_of_cert hp (by simp [br_nieM011LB]) cert_nieM011LB (by rw [br_nieM011LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_M(0, 1, 1)`, their `NIE₂-011`. -/
def nieM011UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    1]

/-- Coefficients of `nieM011UB`, with signs reversed. -/
def br_nieM011UB : List Branch := [
  ⟨-2, [1, 1, 0, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, -1, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, 0, -1, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM011UB : Cert (H ⟨𝟘, 𝟙, 𝟘, 𝟙⟩ ⟨𝟘, 𝟙, 𝟙, 𝟙⟩) br_nieM011UB = true := by
  decide +kernel

theorem nieM011_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieM 𝟘 𝟙 𝟙 q = t} (nieM011UB p) := by
  simp only [nieM_eq_total]
  exact greatest_of_cert hp (by simp [br_nieM011UB]) cert_nieM011UB (by rw [br_nieM011UB]; match_branches hp)

/-! ## `NIE_M(1, 0, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_M(1, 0, 0)`, their `NIE₂-100`. -/
def nieM100LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙
      - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -1]

/-- Coefficients of `nieM100LB`. -/
def br_nieM100LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [-1, -1, -1, -1, -1, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 0, -1, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 1, 0, 0], [-1, -1, -1, -1, 0, 0, -1, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM100LB : Cert (H ⟨𝟙, 𝟘, 𝟙, 𝟘⟩ ⟨𝟙, 𝟘, 𝟘, 𝟘⟩) br_nieM100LB = true := by
  decide +kernel

theorem nieM100_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieM 𝟙 𝟘 𝟘 q = t} (nieM100LB p) := by
  simp only [nieM_eq_total]
  exact least_of_cert hp (by simp [br_nieM100LB]) cert_nieM100LB (by rw [br_nieM100LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_M(1, 0, 0)`, their `NIE₂-100`. -/
def nieM100UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    1]

/-- Coefficients of `nieM100UB`, with signs reversed. -/
def br_nieM100UB : List Branch := [
  ⟨-2, [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [-1, -1, -1, -1, 0, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM100UB : Cert (H ⟨𝟙, 𝟘, 𝟘, 𝟘⟩ ⟨𝟙, 𝟘, 𝟙, 𝟘⟩) br_nieM100UB = true := by
  decide +kernel

theorem nieM100_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieM 𝟙 𝟘 𝟘 q = t} (nieM100UB p) := by
  simp only [nieM_eq_total]
  exact greatest_of_cert hp (by simp [br_nieM100UB]) cert_nieM100UB (by rw [br_nieM100UB]; match_branches hp)

/-! ## `NIE_M(1, 0, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_M(1, 0, 1)`, their `NIE₂-101`. -/
def nieM101LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙
      - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -1]

/-- Coefficients of `nieM101LB`. -/
def br_nieM101LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [-1, -1, -1, -1, -1, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 0, -1, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 1, 0, 0], [-1, -1, -1, -1, 0, 0, -1, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM101LB : Cert (H ⟨𝟙, 𝟘, 𝟙, 𝟙⟩ ⟨𝟙, 𝟘, 𝟘, 𝟙⟩) br_nieM101LB = true := by
  decide +kernel

theorem nieM101_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieM 𝟙 𝟘 𝟙 q = t} (nieM101LB p) := by
  simp only [nieM_eq_total]
  exact least_of_cert hp (by simp [br_nieM101LB]) cert_nieM101LB (by rw [br_nieM101LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_M(1, 0, 1)`, their `NIE₂-101`. -/
def nieM101UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    1]

/-- Coefficients of `nieM101UB`, with signs reversed. -/
def br_nieM101UB : List Branch := [
  ⟨-2, [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [-1, -1, -1, -1, 0, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩]

lemma cert_nieM101UB : Cert (H ⟨𝟙, 𝟘, 𝟘, 𝟙⟩ ⟨𝟙, 𝟘, 𝟙, 𝟙⟩) br_nieM101UB = true := by
  decide +kernel

theorem nieM101_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieM 𝟙 𝟘 𝟙 q = t} (nieM101UB p) := by
  simp only [nieM_eq_total]
  exact greatest_of_cert hp (by simp [br_nieM101UB]) cert_nieM101UB (by rw [br_nieM101UB]; match_branches hp)

/-! ## `NIE_M(1, 1, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_M(1, 1, 0)`, their `NIE₂-110`. -/
def nieM110LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    -1 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙
      + p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -1 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    -1 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘]

/-- Coefficients of `nieM110LB`. -/
def br_nieM110LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [-1, 0, 0, -1, -1, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 0, -1, 0]⟩,
  ⟨0, [0, 0, -1, -1, -1, -1, 0, 0], [-1, 0, -1, -1, -1, -1, -1, 0]⟩,
  ⟨0, [0, 0, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, -1, -1, 0]⟩,
  ⟨-1, [-1, -1, 0, 0, -1, -1, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 0, 1, 1, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 1, 0, 0], [0, -1, -1, 0, 0, 0, -1, 0]⟩,
  ⟨-1, [1, 1, 0, 0, 1, 1, 0, 0], [0, -1, -1, 0, 0, -1, -1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, -1, -1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [1, 1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, -1, -1, 0]⟩]

lemma cert_nieM110LB : Cert (H ⟨𝟙, 𝟙, 𝟙, 𝟘⟩ ⟨𝟙, 𝟙, 𝟘, 𝟘⟩) (trivialBranch :: br_nieM110LB) = true := by
  decide +kernel

theorem nieM110_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieM 𝟙 𝟙 𝟘 q = t} (nieM110LB p) := by
  simp only [nieM_eq_total]
  refine least_of_cert_trivial hp cert_nieM110LB (by rw [br_nieM110LB]; match_branches hp)
    ⟨-1 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙
          + p 𝟙 𝟙 𝟙 𝟘, by simp, -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙
          - p 𝟙 𝟙 𝟙 𝟘, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_M(1, 1, 0)`, their `NIE₂-110`. -/
def nieM110UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟙 𝟘,
    1 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘]

/-- Coefficients of `nieM110UB`, with signs reversed. -/
def br_nieM110UB : List Branch := [
  ⟨-2, [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 1, 1, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, -1, -1, -1, -1, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, -1, -1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 1, 1, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨0, [-1, -1, 0, 0, -1, -1, 0, 0], [0, -1, -1, 0, 0, -1, -1, 0]⟩,
  ⟨-1, [0, 0, 1, 1, 0, 0, 0, 0], [0, -1, 0, 0, 0, -1, -1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [0, -1, -1, 0, 0, -1, 0, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 1, 1, 0, 0], [0, 1, 1, 0, 1, 1, 1, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]⟩,
  ⟨-1, [-1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]⟩]

lemma cert_nieM110UB : Cert (H ⟨𝟙, 𝟙, 𝟘, 𝟘⟩ ⟨𝟙, 𝟙, 𝟙, 𝟘⟩) (trivialBranch :: br_nieM110UB) = true := by
  decide +kernel

theorem nieM110_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieM 𝟙 𝟙 𝟘 q = t} (nieM110UB p) := by
  simp only [nieM_eq_total]
  refine greatest_of_cert_trivial hp cert_nieM110UB (by rw [br_nieM110UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟙
          - p 𝟙 𝟙 𝟙 𝟘, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟙 𝟘 𝟙 + p 𝟙 𝟙 𝟙 𝟘, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_M(1, 1, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_M(1, 1, 1)`, their `NIE₂-111`. -/
def nieM111LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟙 𝟘 𝟘,
    -p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘]

/-- Coefficients of `nieM111LB`. -/
def br_nieM111LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [-1, 0, -1, 0, -1, 0, 0, 0]⟩,
  ⟨0, [0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, -1, 0, -1, 0, -1, 0]⟩,
  ⟨-1, [0, 0, 1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, -1, 0, -1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 1, 0, 0], [-1, 0, -1, 0, 0, 0, -1, 0]⟩,
  ⟨-1, [1, 1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, -1, 0, -1, 0]⟩]

lemma cert_nieM111LB : Cert (H ⟨𝟙, 𝟙, 𝟙, 𝟙⟩ ⟨𝟙, 𝟙, 𝟘, 𝟙⟩) br_nieM111LB = true := by
  decide +kernel

theorem nieM111_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieM 𝟙 𝟙 𝟙 q = t} (nieM111LB p) := by
  simp only [nieM_eq_total]
  exact least_of_cert hp (by simp [br_nieM111LB]) cert_nieM111LB (by rw [br_nieM111LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_M(1, 1, 1)`, their `NIE₂-111`. -/
def nieM111UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙
      + p 𝟙 𝟙 𝟘 𝟙]

/-- Coefficients of `nieM111UB`, with signs reversed. -/
def br_nieM111UB : List Branch := [
  ⟨-2, [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 1, 0, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0]⟩,
  ⟨-2, [0, 0, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 1, 1, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 1, 1, 1, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [0, -1, 0, -1, 0, -1, 0, 0]⟩]

lemma cert_nieM111UB : Cert (H ⟨𝟙, 𝟙, 𝟘, 𝟙⟩ ⟨𝟙, 𝟙, 𝟙, 𝟙⟩) br_nieM111UB = true := by
  decide +kernel

theorem nieM111_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieM 𝟙 𝟙 𝟙 q = t} (nieM111UB p) := by
  simp only [nieM_eq_total]
  exact greatest_of_cert hp (by simp [br_nieM111UB]) cert_nieM111UB (by rw [br_nieM111UB]; match_branches hp)

/-! ## Every index triple -/

/-- The Gabriel et al. (2023) lower bound on `NIE_M(a, a', a'')`. -/
def nieMLB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → Bool → Bool → ℝ
  | 𝟘, 𝟘, 𝟘 => nieM000LB p
  | 𝟘, 𝟘, 𝟙 => nieM001LB p
  | 𝟘, 𝟙, 𝟘 => nieM010LB p
  | 𝟘, 𝟙, 𝟙 => nieM011LB p
  | 𝟙, 𝟘, 𝟘 => nieM100LB p
  | 𝟙, 𝟘, 𝟙 => nieM101LB p
  | 𝟙, 𝟙, 𝟘 => nieM110LB p
  | 𝟙, 𝟙, 𝟙 => nieM111LB p

/-- The Gabriel et al. (2023) upper bound on `NIE_M(a, a', a'')`. -/
def nieMUB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → Bool → Bool → ℝ
  | 𝟘, 𝟘, 𝟘 => nieM000UB p
  | 𝟘, 𝟘, 𝟙 => nieM001UB p
  | 𝟘, 𝟙, 𝟘 => nieM010UB p
  | 𝟘, 𝟙, 𝟙 => nieM011UB p
  | 𝟙, 𝟘, 𝟘 => nieM100UB p
  | 𝟙, 𝟘, 𝟙 => nieM101UB p
  | 𝟙, 𝟙, 𝟘 => nieM110UB p
  | 𝟙, 𝟙, 𝟙 => nieM111UB p

/-- **Sharp lower bound on `NIE_M(a, a', a'')`**, for every `(a, a', a'')`, under
fully-joint randomization and consistency. -/
theorem nieM_isLeast (hp : IsObs2 p) (a a' a'' : Bool) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieM a a' a'' q = t} (nieMLB p a a' a'') := by
  cases a <;> cases a' <;> cases a''
  · exact nieM000_isLeast hp
  · exact nieM001_isLeast hp
  · exact nieM010_isLeast hp
  · exact nieM011_isLeast hp
  · exact nieM100_isLeast hp
  · exact nieM101_isLeast hp
  · exact nieM110_isLeast hp
  · exact nieM111_isLeast hp

/-- **Sharp upper bound on `NIE_M(a, a', a'')`**, for every `(a, a', a'')`, under
fully-joint randomization and consistency. -/
theorem nieM_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieM a a' a'' q = t} (nieMUB p a a' a'') := by
  cases a <;> cases a' <;> cases a''
  · exact nieM000_isGreatest hp
  · exact nieM001_isGreatest hp
  · exact nieM010_isGreatest hp
  · exact nieM011_isGreatest hp
  · exact nieM100_isGreatest hp
  · exact nieM101_isGreatest hp
  · exact nieM110_isGreatest hp
  · exact nieM111_isGreatest hp

/-- **Sharp lower bound on `NIE_M(a, a', a'')`** under partial-joint randomization `eq:Rsw2`,
for every allocation ratio. -/
theorem nieM_sw_isLeast (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Fsw2 p, nieM a a' a'' (mix2 lam qq) = t} (nieMLB p a a' a'') := by
  rw [sw2_values_eq (nieM a a' a'') hlam]; exact nieM_isLeast hp a a' a''

/-- **Sharp upper bound on `NIE_M(a, a', a'')`** under partial-joint randomization `eq:Rsw2`,
for every allocation ratio. -/
theorem nieM_sw_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Fsw2 p, nieM a a' a'' (mix2 lam qq) = t} (nieMUB p a a' a'') := by
  rw [sw2_values_eq (nieM a a' a'') hlam]; exact nieM_isGreatest hp a a' a''

/-- **Sharp lower bound on `NIE_M(a, a', a'')`** under total randomization `totR2`,
for every allocation ratio. -/
theorem nieM_tot_isLeast (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Ftot2 p, nieM a a' a'' (mix2 lam qq) = t} (nieMLB p a a' a'') := by
  rw [tot2_values_eq (nieM a a' a'') hlam]; exact nieM_isLeast hp a a' a''

/-- **Sharp upper bound on `NIE_M(a, a', a'')`** under total randomization `totR2`,
for every allocation ratio. -/
theorem nieM_tot_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Ftot2 p, nieM a a' a'' (mix2 lam qq) = t} (nieMUB p a a' a'') := by
  rw [tot2_values_eq (nieM a a' a'') hlam]; exact nieM_isGreatest hp a a' a''

end Setting2
end SeparableBounds
