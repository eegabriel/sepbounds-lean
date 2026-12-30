import Mathlib

/-!
# Shared notation and pushforward lemmas

Two things used throughout: the `𝟘` / `𝟙` abbreviations for the two levels of a
binary variable, and the elementary lemmas for summing a function against a
measure pushed forward along a map between finite types.  The pushforward lemmas
are what let a linear program on one response-type space be identified with a
linear program on another.
-/

namespace SeparableBounds

open Finset

/-- `𝟘` abbreviates the Boolean `false`, standing for the level `0`. -/
scoped notation "𝟘" => false
/-- `𝟙` abbreviates the Boolean `true`, standing for the level `1`. -/
scoped notation "𝟙" => true

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Summing a linear functional against a pushforward measure. -/
lemma sum_push_gen (f : α → β) (g : α → ℝ) (h : β → ℝ) :
    ∑ b, h b * (∑ a, if f a = b then g a else 0) = ∑ a, h (f a) * g a := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- A pushforward measure has the same total mass. -/
lemma sum_push_total (f : α → β) (g : α → ℝ) :
    ∑ b, (∑ a, if f a = b then g a else 0) = ∑ a, g a := by
  have := sum_push_gen f g (fun _ => (1 : ℝ))
  simpa using this

omit [Fintype β] in
/-- The pushforward mass of a set is the mass of its preimage. -/
lemma sum_push_mem_gen (C : Finset β) (f : α → β) (g : α → ℝ) :
    ∑ b ∈ C, (∑ a, if f a = b then g a else 0) = ∑ a, if f a ∈ C then g a else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

/-! ## The mixture argument

Three of the results in this development have the same shape: a program whose
decision variables are a *pair* of arm-conditional laws, tied so loosely that
each member of the pair is separately feasible for the corresponding
single-law program, and an estimand evaluated at the `λ`-mixture of the pair.
Whenever that happens the two programs have the same attainable values, for
every objective and every `λ`.

This is the argument of Section `app:elim` of the Supplementary Materials,
isolated from the response types it is applied to.  It is pure convexity: the
only inputs are that each member of a tied pair is feasible for the single-law
program, that the single-law program is closed under mixtures, and that the
diagonal of the single-law program is a tied pair. -/

section Mixture

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The `λ`-mixture of a pair of arm-conditional laws. -/
def mixOf (lam : ℝ) (x : E × E) : E := (1 - lam) • x.1 + lam • x.2

@[simp] lemma mixOf_diag (lam : ℝ) (q : E) : mixOf lam (q, q) = q := by
  have h : (1 - lam) + lam = 1 := by ring
  rw [mixOf]
  simp only []
  rw [← add_smul, h, one_smul]

/-- **The mixture argument.**  If each member of every tied pair is separately
feasible for `F`, if `F` is closed under mixtures, and if the diagonal of `F`
consists of tied pairs, then the `λ`-mixtures of the tied pairs are exactly `F`
— for every `λ ∈ [0,1]`. -/
theorem mixOf_image_of_crossing {F : Set E} {G : Set (E × E)}
    (hfst : ∀ x ∈ G, x.1 ∈ F) (hsnd : ∀ x ∈ G, x.2 ∈ F)
    (hmix : ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ Set.Icc (0 : ℝ) 1, mixOf t (a, b) ∈ F)
    (hdiag : ∀ q ∈ F, (q, q) ∈ G)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mixOf lam '' G = F := by
  apply Set.eq_of_subset_of_subset
  · rintro q ⟨x, hx, rfl⟩
    exact hmix _ (hfst x hx) _ (hsnd x hx) _ hlam
  · intro q hq
    exact ⟨(q, q), hdiag q hq, by simp⟩

/-- Equal images mean equal attainable values, for any objective at all. -/
theorem values_eq_of_mixOf_image {F : Set E} {G : Set (E × E)} {lam : ℝ}
    (h : mixOf lam '' G = F) (g : E → ℝ) :
    {t | ∃ x ∈ G, g (mixOf lam x) = t} = {t | ∃ q ∈ F, g q = t} := by
  apply Set.eq_of_subset_of_subset
  · rintro t ⟨x, hx, rfl⟩
    exact ⟨mixOf lam x, h ▸ Set.mem_image_of_mem _ hx, rfl⟩
  · rintro t ⟨q, hq, rfl⟩
    obtain ⟨x, hx, hmix⟩ := h.symm.subset hq
    exact ⟨x, hx, by rw [hmix]⟩

end Mixture

/-! ## Event probabilities

The population-level exclusions of Theorems 2 and 4 are equalities between the
probabilities of events, not restrictions on individual response types.  `prob Q P`
is the `Q`-mass of the event `P`, and the lemmas below are the elementary
inequalities (monotonicity, the Fréchet lower bound, the union bound) that the
sandwich arguments of Section `app:align` of the Supplementary Materials need. -/

section Prob

variable {α : Type*} [Fintype α]

/-- `prob Q P` is the `Q`-mass of the event `P`. -/
def prob (Q : α → ℝ) (P : α → Prop) [DecidablePred P] : ℝ := ∑ x, if P x then Q x else 0

variable {Q : α → ℝ} {P P' P'' : α → Prop} [DecidablePred P] [DecidablePred P']
  [DecidablePred P'']

lemma prob_nonneg (hQ : ∀ x, 0 ≤ Q x) : 0 ≤ prob Q P :=
  sum_nonneg fun x _ => by split_ifs <;> simp [hQ x]

lemma prob_mono (hQ : ∀ x, 0 ≤ Q x) (h : ∀ x, P x → P' x) : prob Q P ≤ prob Q P' :=
  sum_le_sum fun x _ => by
    by_cases hx : P x
    · simp [hx, h x hx]
    · simp only [hx, if_false]; split_ifs <;> simp [hQ x]

lemma prob_le_one (hQ : ∀ x, 0 ≤ Q x) (h1 : ∑ x, Q x = 1) : prob Q P ≤ 1 :=
  h1 ▸ sum_le_sum fun x _ => by split_ifs <;> simp [hQ x]

/-- The complement rule. -/
lemma prob_not (h1 : ∑ x, Q x = 1) : prob Q (fun x => ¬ P x) = 1 - prob Q P := by
  rw [← h1, prob, prob, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases hx : P x <;> simp [hx]

/-- The union bound, in the form the upper limits use. -/
lemma prob_le_add (hQ : ∀ x, 0 ≤ Q x) (h : ∀ x, P x → P' x ∨ P'' x) :
    prob Q P ≤ prob Q P' + prob Q P'' := by
  rw [prob, prob, prob, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by
    have := hQ x
    by_cases hx : P x
    · rcases h x hx with h' | h' <;> simp only [hx, h', if_true] <;> split_ifs <;> linarith
    · simp only [hx, if_false]; split_ifs <;> linarith

/-- The Fréchet lower bound on the probability of a conjunction. -/
lemma prob_and_ge (hQ : ∀ x, 0 ≤ Q x) (h1 : ∑ x, Q x = 1) :
    prob Q P + prob Q P' - 1 ≤ prob Q (fun x => P x ∧ P' x) := by
  rw [← h1, prob, prob, prob, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun x _ => by
    have := hQ x
    by_cases hx : P x <;> by_cases hx' : P' x <;> (simp [hx, hx']; try linarith)

/-- Two events that agree wherever `Q` has mass have the same probability. -/
lemma prob_congr (h : ∀ x, Q x ≠ 0 → (P x ↔ P' x)) : prob Q P = prob Q P' :=
  sum_congr rfl fun x _ => by
    by_cases hx : Q x = 0
    · simp [hx]
    · simp [h x hx]

/-- Splitting an event along the value of a Boolean coordinate. -/
lemma prob_split (C : α → Bool) :
    prob Q P = ∑ b, prob Q (fun x => P x ∧ C x = b) := by
  simp only [prob]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  by_cases hx : P x <;> rcases Bool.eq_false_or_eq_true (C x) with h | h <;> simp [hx, h]

lemma prob_eq_sum_filter : prob Q P = ∑ x ∈ univ.filter P, Q x := by
  rw [prob, sum_filter]

end Prob

end SeparableBounds
