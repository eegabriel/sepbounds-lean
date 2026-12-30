import SeparableBounds.Basic

/-!
# Independent blocks, for the Fréchet results

The Fréchet results (Results 1, 3 and 4) assume single-world independence, a
nonlinear constraint on the response-type law, so their attaining laws are built
as products.  This file collects the pieces.

* `bern ρ` is a Bernoulli law, and `cpl κ ρ` the law on `Z × (X → Bool)` that
  draws `z ~ κ` and then the coordinates `Y x` independently with
  `Pr{Y x = 1 ∣ z} = ρ x z`.  `sum_cpl` computes the probability of an event on
  `z` together with one coordinate `Y (c z)`, which may depend on `z`.
* `blockLaw emb A B` pushes the product of two independent blocks forward to a
  response-type space.  `prob_blockLaw` factors the probability of any event that
  splits as an event on each block.  Single-world independence then holds
  automatically for every pair of counterfactuals that sit in different blocks.
* `frechet_cell` is the per-term Fréchet step.  `div_le_of_eq_mul` and
  `le_ite_div_of_eq_mul` turn `Pr{M(a) = m, Y(a, m) = 1} = Pr{M(a) = m} · θ` into
  bounds on `θ` that hold whether or not `Pr{M(a) = m}` vanishes.
-/

namespace SeparableBounds

open Finset

/-! ## Arithmetic -/

/-- `d * (n / d) = n` whenever `0 ≤ n ≤ d`. -/
lemma mul_div_of_le {n d : ℝ} (h0 : 0 ≤ n) (h : n ≤ d) : d * (n / d) = n := by
  by_cases hd : d = 0
  · subst hd; simp only [div_zero, mul_zero]; linarith
  · field_simp

lemma div_mem_unit {n d : ℝ} (h0 : 0 ≤ n) (h : n ≤ d) : 0 ≤ n / d ∧ n / d ≤ 1 :=
  ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

/-- The lower end of the identification region of `θ` from `n = d θ`: `n / d`
(which is `0` when `d = 0`). -/
lemma div_le_of_eq_mul {n d θ : ℝ} (h : n = d * θ) (h0 : 0 ≤ θ) : n / d ≤ θ := by
  by_cases hd : d = 0
  · simp [hd, h0]
  · rw [h, mul_div_cancel_left₀ _ hd]

/-- The upper end: `n / d`, or `1` when `d = 0`. -/
lemma le_ite_div_of_eq_mul {n d θ : ℝ} (h : n = d * θ) (h1 : θ ≤ 1) :
    θ ≤ if d = 0 then 1 else n / d := by
  split_ifs with hd
  · exact h1
  · rw [h, mul_div_cancel_left₀ _ hd]

/-! ## Bernoulli laws -/

/-- A Bernoulli law with success probability `ρ`. -/
def bern (ρ : ℝ) (b : Bool) : ℝ := if b then ρ else 1 - ρ

lemma bern_nonneg {ρ : ℝ} (h : 0 ≤ ρ ∧ ρ ≤ 1) (b : Bool) : 0 ≤ bern ρ b := by
  cases b <;> simp [bern] <;> linarith [h.1, h.2]

@[simp] lemma bern_true (ρ : ℝ) : bern ρ 𝟙 = ρ := rfl
@[simp] lemma bern_false (ρ : ℝ) : bern ρ 𝟘 = 1 - ρ := rfl

lemma sum_bern (ρ : ℝ) : ∑ b, bern ρ b = 1 := by simp

section Cpl

variable {Z X : Type*} [Fintype Z] [Fintype X] [DecidableEq X]

/-- Draw `z ~ κ`, then the `Y x` independently given `z`, `Pr{Y x = 1 ∣ z} = ρ x z`. -/
def cpl (κ : Z → ℝ) (ρ : X → Z → ℝ) : Z × (X → Bool) → ℝ :=
  fun w => κ w.1 * ∏ x, bern (ρ x w.1) (w.2 x)

omit [Fintype Z] [DecidableEq X] in
lemma cpl_nonneg {κ : Z → ℝ} {ρ : X → Z → ℝ} (hκ : ∀ z, 0 ≤ κ z)
    (hρ : ∀ x z, 0 ≤ ρ x z ∧ ρ x z ≤ 1) (w : Z × (X → Bool)) : 0 ≤ cpl κ ρ w :=
  mul_nonneg (hκ _) (prod_nonneg fun _ _ => bern_nonneg (hρ _ _) _)

lemma sum_prod_bern (r : X → ℝ) : ∑ Y : X → Bool, ∏ x, bern (r x) (Y x) = 1 := by
  rw [← Fintype.prod_sum]; simp

lemma sum_prod_bern_eq (r : X → ℝ) (c : X) (y : Bool) :
    ∑ Y : X → Bool, (if Y c = y then ∏ x, bern (r x) (Y x) else 0) = bern (r c) y := by
  set h : X → Bool → ℝ := fun x b => if x = c then (if b = y then bern (r x) b else 0)
    else bern (r x) b with hh
  have e : ∀ Y : X → Bool, (if Y c = y then ∏ x, bern (r x) (Y x) else 0) = ∏ x, h x (Y x) := by
    intro Y
    by_cases hY : Y c = y
    · rw [if_pos hY]
      exact prod_congr rfl fun x _ => by by_cases hx : x = c <;> simp [hh, hx, hY]
    · rw [if_neg hY, eq_comm]
      exact prod_eq_zero (mem_univ c) (by simp [hh, hY])
  rw [sum_congr rfl fun Y _ => e Y, ← Fintype.prod_sum]
  rw [prod_eq_single c (fun x _ hx => by simp [hh, hx]) (by simp)]
  simp [hh]

/-- The probability of an event on `z` together with the coordinate `Y (c z)`. -/
lemma sum_cpl (κ : Z → ℝ) (ρ : X → Z → ℝ) (P : Z → Prop) [DecidablePred P] (c : Z → X)
    (y : Bool) :
    ∑ w, (if P w.1 ∧ w.2 (c w.1) = y then cpl κ ρ w else 0)
      = ∑ z, if P z then κ z * bern (ρ (c z) z) y else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : P z
  · simp only [hz, true_and, if_true, cpl]
    rw [← sum_prod_bern_eq (fun x => ρ x z) (c z) y, mul_sum]
    exact sum_congr rfl fun Y _ => by split_ifs <;> simp
  · simp [hz]

/-- The probability of an event on `z` alone. -/
lemma sum_cpl_fst (κ : Z → ℝ) (ρ : X → Z → ℝ) (P : Z → Prop) [DecidablePred P] :
    ∑ w, (if P w.1 then cpl κ ρ w else 0) = ∑ z, if P z then κ z else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : P z
  · simp only [hz, if_true, cpl]
    rw [← mul_sum, sum_prod_bern, mul_one]
  · simp [hz]

lemma sum_cpl_total (κ : Z → ℝ) (ρ : X → Z → ℝ) : ∑ w, cpl κ ρ w = ∑ z, κ z := by
  simpa using sum_cpl_fst κ ρ (fun _ => True)

end Cpl

/-! ## Two independent blocks -/

section Blocks

variable {α β τ : Type*} [Fintype α] [Fintype β] [DecidableEq τ]

/-- The law of `emb u w` when `u ~ A` and `w ~ B` are independent. -/
def blockLaw (emb : α → β → τ) (A : α → ℝ) (B : β → ℝ) : τ → ℝ :=
  fun r => ∑ uw : α × β, if emb uw.1 uw.2 = r then A uw.1 * B uw.2 else 0

variable [Fintype τ] {emb : α → β → τ} {A : α → ℝ} {B : β → ℝ}

omit [Fintype τ] in
lemma blockLaw_nonneg (hA : ∀ u, 0 ≤ A u) (hB : ∀ w, 0 ≤ B w) (r : τ) :
    0 ≤ blockLaw emb A B r :=
  sum_nonneg fun uw _ => by split_ifs <;> simp [mul_nonneg (hA _) (hB _)]

lemma prob_blockLaw_eq (P : τ → Prop) [DecidablePred P] :
    prob (blockLaw emb A B) P = ∑ uw : α × β, if P (emb uw.1 uw.2) then A uw.1 * B uw.2 else 0 := by
  rw [prob_eq_sum_filter]
  rw [show (∑ r ∈ univ.filter P, blockLaw emb A B r) = ∑ r ∈ univ.filter P,
      ∑ uw : α × β, if emb uw.1 uw.2 = r then A uw.1 * B uw.2 else 0 from rfl,
    sum_push_mem_gen]
  simp

/-- **Events that split across the blocks have factored probabilities.** -/
lemma prob_blockLaw (P : τ → Prop) [DecidablePred P] (PA : α → Prop) (PB : β → Prop)
    [DecidablePred PA] [DecidablePred PB] (h : ∀ u w, P (emb u w) ↔ PA u ∧ PB w) :
    prob (blockLaw emb A B) P
      = (∑ u, if PA u then A u else 0) * (∑ w, if PB w then B w else 0) := by
  rw [prob_blockLaw_eq, Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  simp only [h]
  by_cases hu : PA u <;> by_cases hw : PB w <;> simp [hu, hw]

lemma sum_blockLaw : ∑ r, blockLaw emb A B r = (∑ u, A u) * (∑ w, B w) := by
  have := prob_blockLaw (emb := emb) (A := A) (B := B) (fun _ => True) (fun _ => True)
    (fun _ => True) (by simp)
  simpa [prob] using this

end Blocks

/-! ## The Fréchet step -/

section FrechetStep

variable {τ : Type*} [Fintype τ] {Q : τ → ℝ} {E F : τ → Prop} [DecidablePred E] [DecidablePred F]

/-- One summand: `Pr(E ∧ F)` lies in the Fréchet interval, once `Pr(E)` is known
and `Pr(F)` is bracketed. -/
lemma frechet_cell (hQ : ∀ x, 0 ≤ Q x) (h1 : ∑ x, Q x = 1) {κ lo hi : ℝ}
    (hE : prob Q E = κ) (hlo : lo ≤ prob Q F) (hhi : prob Q F ≤ hi) :
    max 0 (κ + lo - 1) ≤ prob Q (fun x => E x ∧ F x) ∧
      prob Q (fun x => E x ∧ F x) ≤ min κ hi := by
  have hand := prob_and_ge (P := E) (P' := F) hQ h1
  refine ⟨max_le (prob_nonneg hQ) (by linarith), le_min ?_ ?_⟩
  · rw [← hE]; exact prob_mono hQ fun x h => h.1
  · exact (prob_mono hQ fun x h => h.2).trans hhi

end FrechetStep

end SeparableBounds
