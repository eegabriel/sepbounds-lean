import SeparableBounds.Setting2.PathEffects

/-!
# Indirect effects through `L` only

The Gabriel et al. (2023) bounds on `NIE_L(a, a', a'')`, their `NIE₁-aa'a''`, are sharp for
every `(a, a', a'')`: `nieL_isLeast` and `nieL_isGreatest`, and `nieL_sw_…` and `nieL_tot_…` under
the weaker randomization assumptions.

The formulas are transcribed from
<https://sachsmc.github.io/twomediatorbounds/bounds-lookup.html>, with `p_{y m₁ m₂·x}`
written `p x m₁ m₂ y`.  The method is described in `SeparableBounds.Setting2.Transport`.
-/

namespace SeparableBounds
namespace Setting2

open Finset

variable {p : Bool → Bool → Bool → Bool → ℝ}

/-! ## `NIE_L(0, 0, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_L(0, 0, 0)`, their `NIE₁-000`. -/
def nieL000LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL000LB`. -/
def br_nieL000LB : List Branch := [
  ⟨0, [0, -1, 0, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [1, 0, 1, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 0, 1, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieL000LB : Cert (H ⟨𝟘, 𝟙, 𝟘, 𝟘⟩ ⟨𝟘, 𝟘, 𝟘, 𝟘⟩) br_nieL000LB = true := by
  decide +kernel

theorem nieL000_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieL 𝟘 𝟘 𝟘 q = t} (nieL000LB p) := by
  simp only [nieL_eq_total]
  exact least_of_cert hp (by simp [br_nieL000LB]) cert_nieL000LB (by rw [br_nieL000LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_L(0, 0, 0)`, their `NIE₁-000`. -/
def nieL000UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL000UB`, with signs reversed. -/
def br_nieL000UB : List Branch := [
  ⟨-1, [0, 0, 0, 0, -1, 0, -1, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, 0, -1, 0, -1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, [-1, 0, -1, 0, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieL000UB : Cert (H ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ ⟨𝟘, 𝟙, 𝟘, 𝟘⟩) br_nieL000UB = true := by
  decide +kernel

theorem nieL000_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieL 𝟘 𝟘 𝟘 q = t} (nieL000UB p) := by
  simp only [nieL_eq_total]
  exact greatest_of_cert hp (by simp [br_nieL000UB]) cert_nieL000UB (by rw [br_nieL000UB]; match_branches hp)

/-! ## `NIE_L(0, 0, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_L(0, 0, 1)`, their `NIE₁-001`. -/
def nieL001LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL001LB`. -/
def br_nieL001LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieL001LB : Cert (H ⟨𝟘, 𝟙, 𝟘, 𝟙⟩ ⟨𝟘, 𝟘, 𝟘, 𝟙⟩) (trivialBranch :: br_nieL001LB) = true := by
  decide +kernel

theorem nieL001_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieL 𝟘 𝟘 𝟙 q = t} (nieL001LB p) := by
  simp only [nieL_eq_total]
  refine least_of_cert_trivial hp cert_nieL001LB (by rw [br_nieL001LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_L(0, 0, 1)`, their `NIE₁-001`. -/
def nieL001UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL001UB`, with signs reversed. -/
def br_nieL001UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieL001UB : Cert (H ⟨𝟘, 𝟘, 𝟘, 𝟙⟩ ⟨𝟘, 𝟙, 𝟘, 𝟙⟩) (trivialBranch :: br_nieL001UB) = true := by
  decide +kernel

theorem nieL001_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieL 𝟘 𝟘 𝟙 q = t} (nieL001UB p) := by
  simp only [nieL_eq_total]
  refine greatest_of_cert_trivial hp cert_nieL001UB (by rw [br_nieL001UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_L(0, 1, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_L(0, 1, 0)`, their `NIE₁-010`. -/
def nieL010LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL010LB`. -/
def br_nieL010LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieL010LB : Cert (H ⟨𝟘, 𝟙, 𝟙, 𝟘⟩ ⟨𝟘, 𝟘, 𝟙, 𝟘⟩) (trivialBranch :: br_nieL010LB) = true := by
  decide +kernel

theorem nieL010_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieL 𝟘 𝟙 𝟘 q = t} (nieL010LB p) := by
  simp only [nieL_eq_total]
  refine least_of_cert_trivial hp cert_nieL010LB (by rw [br_nieL010LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_L(0, 1, 0)`, their `NIE₁-010`. -/
def nieL010UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL010UB`, with signs reversed. -/
def br_nieL010UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieL010UB : Cert (H ⟨𝟘, 𝟘, 𝟙, 𝟘⟩ ⟨𝟘, 𝟙, 𝟙, 𝟘⟩) (trivialBranch :: br_nieL010UB) = true := by
  decide +kernel

theorem nieL010_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieL 𝟘 𝟙 𝟘 q = t} (nieL010UB p) := by
  simp only [nieL_eq_total]
  refine greatest_of_cert_trivial hp cert_nieL010UB (by rw [br_nieL010UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_L(0, 1, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_L(0, 1, 1)`, their `NIE₁-011`. -/
def nieL011LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    -1 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙]

/-- Coefficients of `nieL011LB`. -/
def br_nieL011LB : List Branch := [
  ⟨0, [-1, -1, 0, -1, 0, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 1, 0, 0, 0, 1, 0], [-1, -1, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 1, 0], [-1, -1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 1, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 1, 0, 1, 0, 0, 0], [0, 0, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-1, [0, -1, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 0, 0]⟩]

lemma cert_nieL011LB : Cert (H ⟨𝟘, 𝟙, 𝟙, 𝟙⟩ ⟨𝟘, 𝟘, 𝟙, 𝟙⟩) (trivialBranch :: br_nieL011LB) = true := by
  decide +kernel

theorem nieL011_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieL 𝟘 𝟙 𝟙 q = t} (nieL011LB p) := by
  simp only [nieL_eq_total]
  refine least_of_cert_trivial hp cert_nieL011LB (by rw [br_nieL011LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_L(0, 1, 1)`, their `NIE₁-011`. -/
def nieL011UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙,
    1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    1 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    1 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    1 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟘
      + p 𝟙 𝟙 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘
      + p 𝟙 𝟘 𝟘 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟘 𝟙 𝟙 𝟘 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟙 𝟘 𝟘 + p 𝟙 𝟙 𝟘 𝟙]

/-- Coefficients of `nieL011UB`, with signs reversed. -/
def br_nieL011UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, -1, -1, -1, 0], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 1, 0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0]⟩,
  ⟨-2, [0, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 1, 0, 1, 0, 0], [0, 0, -1, -1, -1, -1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, 0, 0]⟩,
  ⟨-1, [-1, 0, -1, -1, -1, -1, -1, 0], [0, 0, 1, 1, 1, 1, 0, 0]⟩,
  ⟨-1, [-1, 0, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, -1, 0], [-1, -1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, 0, -1, -1, -1, 0], [-1, -1, 0, 0, -1, -1, 0, 0]⟩]

lemma cert_nieL011UB : Cert (H ⟨𝟘, 𝟘, 𝟙, 𝟙⟩ ⟨𝟘, 𝟙, 𝟙, 𝟙⟩) (trivialBranch :: br_nieL011UB) = true := by
  decide +kernel

theorem nieL011_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieL 𝟘 𝟙 𝟙 q = t} (nieL011UB p) := by
  simp only [nieL_eq_total]
  refine greatest_of_cert_trivial hp cert_nieL011UB (by rw [br_nieL011UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_L(1, 0, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_L(1, 0, 0)`, their `NIE₁-100`. -/
def nieL100LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙
      - p 𝟙 𝟘 𝟙 𝟘,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘
      - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙
      - p 𝟙 𝟙 𝟙 𝟘,
    -1 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -1 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙,
    -1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙
      - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙,
    -1 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟙 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙 + p 𝟙 𝟙 𝟘 𝟙]

/-- Coefficients of `nieL100LB`. -/
def br_nieL100LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [-1, -1, -1, 0, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, 0, 0, -1, -1, 0, 0], [-1, -1, -1, 0, -1, -1, -1, 0]⟩,
  ⟨0, [-1, -1, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, -1, -1, 0]⟩,
  ⟨-1, [0, 0, -1, -1, -1, -1, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, -1, -1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, -1, 0]⟩,
  ⟨-1, [0, 0, 1, 1, 1, 1, 0, 0], [-1, 0, -1, -1, -1, -1, -1, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 1, 0, 0], [-1, 0, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 1, 0, 0]⟩]

lemma cert_nieL100LB : Cert (H ⟨𝟙, 𝟙, 𝟘, 𝟘⟩ ⟨𝟙, 𝟘, 𝟘, 𝟘⟩) (trivialBranch :: br_nieL100LB) = true := by
  decide +kernel

theorem nieL100_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieL 𝟙 𝟘 𝟘 q = t} (nieL100LB p) := by
  simp only [nieL_eq_total]
  refine least_of_cert_trivial hp cert_nieL100LB (by rw [br_nieL100LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_L(1, 0, 0)`, their `NIE₁-100`. -/
def nieL100UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟘 𝟘,
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘,
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘,
    1 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘,
    1 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘,
    2 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 - p 𝟘 𝟙 𝟘 𝟘 - p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    2 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙
      + p 𝟙 𝟘 𝟙 𝟙,
    1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟙 𝟘 𝟘 + p 𝟘 𝟙 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟙 𝟘]

/-- Coefficients of `nieL100UB`, with signs reversed. -/
def br_nieL100UB : List Branch := [
  ⟨-2, [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 1, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, [0, 0, -1, -1, -1, -1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0]⟩,
  ⟨-1, [0, 0, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨-1, [0, 0, 0, 0, -1, -1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 1, 1, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 1, 1, 0, 0], [0, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [0, 0, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, -1, -1, 0, 0], [-1, -1, 0, -1, 0, 0, 0, 0]⟩,
  ⟨-1, [-1, -1, 0, 0, -1, -1, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0]⟩]

lemma cert_nieL100UB : Cert (H ⟨𝟙, 𝟘, 𝟘, 𝟘⟩ ⟨𝟙, 𝟙, 𝟘, 𝟘⟩) (trivialBranch :: br_nieL100UB) = true := by
  decide +kernel

theorem nieL100_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieL 𝟙 𝟘 𝟘 q = t} (nieL100UB p) := by
  simp only [nieL_eq_total]
  refine greatest_of_cert_trivial hp cert_nieL100UB (by rw [br_nieL100UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_L(1, 0, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_L(1, 0, 1)`, their `NIE₁-101`. -/
def nieL101LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL101LB`. -/
def br_nieL101LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieL101LB : Cert (H ⟨𝟙, 𝟙, 𝟘, 𝟙⟩ ⟨𝟙, 𝟘, 𝟘, 𝟙⟩) (trivialBranch :: br_nieL101LB) = true := by
  decide +kernel

theorem nieL101_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieL 𝟙 𝟘 𝟙 q = t} (nieL101LB p) := by
  simp only [nieL_eq_total]
  refine least_of_cert_trivial hp cert_nieL101LB (by rw [br_nieL101LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_L(1, 0, 1)`, their `NIE₁-101`. -/
def nieL101UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL101UB`, with signs reversed. -/
def br_nieL101UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieL101UB : Cert (H ⟨𝟙, 𝟘, 𝟘, 𝟙⟩ ⟨𝟙, 𝟙, 𝟘, 𝟙⟩) (trivialBranch :: br_nieL101UB) = true := by
  decide +kernel

theorem nieL101_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieL 𝟙 𝟘 𝟙 q = t} (nieL101UB p) := by
  simp only [nieL_eq_total]
  refine greatest_of_cert_trivial hp cert_nieL101UB (by rw [br_nieL101UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_L(1, 1, 0)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_L(1, 1, 0)`, their `NIE₁-110`. -/
def nieL110LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙,
    -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
      + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL110LB`. -/
def br_nieL110LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩,
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩]

lemma cert_nieL110LB : Cert (H ⟨𝟙, 𝟙, 𝟙, 𝟘⟩ ⟨𝟙, 𝟘, 𝟙, 𝟘⟩) (trivialBranch :: br_nieL110LB) = true := by
  decide +kernel

theorem nieL110_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieL 𝟙 𝟙 𝟘 q = t} (nieL110LB p) := by
  simp only [nieL_eq_total]
  refine least_of_cert_trivial hp cert_nieL110LB (by rw [br_nieL110LB]; match_branches hp)
    ⟨-p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟘 𝟙 𝟙, by simp, -2 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘
          + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-- The Gabriel et al. (2023) upper bound on `NIE_L(1, 1, 0)`, their `NIE₁-110`. -/
def nieL110UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL110UB`, with signs reversed. -/
def br_nieL110UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0]⟩]

lemma cert_nieL110UB : Cert (H ⟨𝟙, 𝟘, 𝟙, 𝟘⟩ ⟨𝟙, 𝟙, 𝟙, 𝟘⟩) (trivialBranch :: br_nieL110UB) = true := by
  decide +kernel

theorem nieL110_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieL 𝟙 𝟙 𝟘 q = t} (nieL110UB p) := by
  simp only [nieL_eq_total]
  refine greatest_of_cert_trivial hp cert_nieL110UB (by rw [br_nieL110UB]; match_branches hp)
    ⟨2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
          - p 𝟙 𝟘 𝟙 𝟙, by simp, p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟘 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟘 + p 𝟙 𝟘 𝟙 𝟙, by simp, ?_⟩
  pair_bound hp

/-! ## `NIE_L(1, 1, 1)` -/

/-- The Gabriel et al. (2023) lower bound on `NIE_L(1, 1, 1)`, their `NIE₁-111`. -/
def nieL111LB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  maxOf [
    -p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘,
    -p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    -1 + p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘]

/-- Coefficients of `nieL111LB`. -/
def br_nieL111LB : List Branch := [
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [-1, 0, -1, 0, 0, 0, 0, 0]⟩,
  ⟨0, [0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, -1, 0, -1, 0, -1, 0]⟩,
  ⟨-1, [1, 1, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, -1, 0]⟩]

lemma cert_nieL111LB : Cert (H ⟨𝟙, 𝟙, 𝟙, 𝟙⟩ ⟨𝟙, 𝟘, 𝟙, 𝟙⟩) br_nieL111LB = true := by
  decide +kernel

theorem nieL111_isLeast (hp : IsObs2 p) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieL 𝟙 𝟙 𝟙 q = t} (nieL111LB p) := by
  simp only [nieL_eq_total]
  exact least_of_cert hp (by simp [br_nieL111LB]) cert_nieL111LB (by rw [br_nieL111LB]; match_branches hp)

/-- The Gabriel et al. (2023) upper bound on `NIE_L(1, 1, 1)`, their `NIE₁-111`. -/
def nieL111UB (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  minOf [
    2 - p 𝟘 𝟘 𝟘 𝟘 - p 𝟘 𝟘 𝟘 𝟙 - p 𝟘 𝟘 𝟙 𝟘 - p 𝟘 𝟘 𝟙 𝟙 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟘 𝟙 - p 𝟙 𝟘 𝟙 𝟘
      - p 𝟙 𝟘 𝟙 𝟙 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    1 - p 𝟙 𝟘 𝟘 𝟘 - p 𝟙 𝟘 𝟙 𝟘 - p 𝟙 𝟙 𝟘 𝟘 - p 𝟙 𝟙 𝟙 𝟘,
    p 𝟘 𝟘 𝟘 𝟘 + p 𝟘 𝟘 𝟘 𝟙 + p 𝟘 𝟘 𝟙 𝟘 + p 𝟘 𝟘 𝟙 𝟙 + p 𝟙 𝟘 𝟘 𝟙 + p 𝟙 𝟘 𝟙 𝟙]

/-- Coefficients of `nieL111UB`, with signs reversed. -/
def br_nieL111UB : List Branch := [
  ⟨-2, [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0]⟩,
  ⟨-1, [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0]⟩,
  ⟨0, [-1, -1, -1, -1, 0, 0, 0, 0], [0, -1, 0, -1, 0, 0, 0, 0]⟩]

lemma cert_nieL111UB : Cert (H ⟨𝟙, 𝟘, 𝟙, 𝟙⟩ ⟨𝟙, 𝟙, 𝟙, 𝟙⟩) br_nieL111UB = true := by
  decide +kernel

theorem nieL111_isGreatest (hp : IsObs2 p) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieL 𝟙 𝟙 𝟙 q = t} (nieL111UB p) := by
  simp only [nieL_eq_total]
  exact greatest_of_cert hp (by simp [br_nieL111UB]) cert_nieL111UB (by rw [br_nieL111UB]; match_branches hp)

/-! ## Every index triple -/

/-- The Gabriel et al. (2023) lower bound on `NIE_L(a, a', a'')`. -/
def nieLLB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → Bool → Bool → ℝ
  | 𝟘, 𝟘, 𝟘 => nieL000LB p
  | 𝟘, 𝟘, 𝟙 => nieL001LB p
  | 𝟘, 𝟙, 𝟘 => nieL010LB p
  | 𝟘, 𝟙, 𝟙 => nieL011LB p
  | 𝟙, 𝟘, 𝟘 => nieL100LB p
  | 𝟙, 𝟘, 𝟙 => nieL101LB p
  | 𝟙, 𝟙, 𝟘 => nieL110LB p
  | 𝟙, 𝟙, 𝟙 => nieL111LB p

/-- The Gabriel et al. (2023) upper bound on `NIE_L(a, a', a'')`. -/
def nieLUB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → Bool → Bool → ℝ
  | 𝟘, 𝟘, 𝟘 => nieL000UB p
  | 𝟘, 𝟘, 𝟙 => nieL001UB p
  | 𝟘, 𝟙, 𝟘 => nieL010UB p
  | 𝟘, 𝟙, 𝟙 => nieL011UB p
  | 𝟙, 𝟘, 𝟘 => nieL100UB p
  | 𝟙, 𝟘, 𝟙 => nieL101UB p
  | 𝟙, 𝟙, 𝟘 => nieL110UB p
  | 𝟙, 𝟙, 𝟙 => nieL111UB p

/-- **Sharp lower bound on `NIE_L(a, a', a'')`**, for every `(a, a', a'')`, under
fully-joint randomization and consistency. -/
theorem nieL_isLeast (hp : IsObs2 p) (a a' a'' : Bool) :
    IsLeast {t | ∃ q ∈ Fjoint2 p, nieL a a' a'' q = t} (nieLLB p a a' a'') := by
  cases a <;> cases a' <;> cases a''
  · exact nieL000_isLeast hp
  · exact nieL001_isLeast hp
  · exact nieL010_isLeast hp
  · exact nieL011_isLeast hp
  · exact nieL100_isLeast hp
  · exact nieL101_isLeast hp
  · exact nieL110_isLeast hp
  · exact nieL111_isLeast hp

/-- **Sharp upper bound on `NIE_L(a, a', a'')`**, for every `(a, a', a'')`, under
fully-joint randomization and consistency. -/
theorem nieL_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) :
    IsGreatest {t | ∃ q ∈ Fjoint2 p, nieL a a' a'' q = t} (nieLUB p a a' a'') := by
  cases a <;> cases a' <;> cases a''
  · exact nieL000_isGreatest hp
  · exact nieL001_isGreatest hp
  · exact nieL010_isGreatest hp
  · exact nieL011_isGreatest hp
  · exact nieL100_isGreatest hp
  · exact nieL101_isGreatest hp
  · exact nieL110_isGreatest hp
  · exact nieL111_isGreatest hp

/-- **Sharp lower bound on `NIE_L(a, a', a'')`** under partial-joint randomization `eq:Rsw2`,
for every allocation ratio. -/
theorem nieL_sw_isLeast (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Fsw2 p, nieL a a' a'' (mix2 lam qq) = t} (nieLLB p a a' a'') := by
  rw [sw2_values_eq (nieL a a' a'') hlam]; exact nieL_isLeast hp a a' a''

/-- **Sharp upper bound on `NIE_L(a, a', a'')`** under partial-joint randomization `eq:Rsw2`,
for every allocation ratio. -/
theorem nieL_sw_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Fsw2 p, nieL a a' a'' (mix2 lam qq) = t} (nieLUB p a a' a'') := by
  rw [sw2_values_eq (nieL a a' a'') hlam]; exact nieL_isGreatest hp a a' a''

/-- **Sharp lower bound on `NIE_L(a, a', a'')`** under total randomization `totR2`,
for every allocation ratio. -/
theorem nieL_tot_isLeast (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ Ftot2 p, nieL a a' a'' (mix2 lam qq) = t} (nieLLB p a a' a'') := by
  rw [tot2_values_eq (nieL a a' a'') hlam]; exact nieL_isLeast hp a a' a''

/-- **Sharp upper bound on `NIE_L(a, a', a'')`** under total randomization `totR2`,
for every allocation ratio. -/
theorem nieL_tot_isGreatest (hp : IsObs2 p) (a a' a'' : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ Ftot2 p, nieL a a' a'' (mix2 lam qq) = t} (nieLUB p a a' a'') := by
  rw [tot2_values_eq (nieL a a' a'') hlam]; exact nieL_isGreatest hp a a' a''

end Setting2
end SeparableBounds
