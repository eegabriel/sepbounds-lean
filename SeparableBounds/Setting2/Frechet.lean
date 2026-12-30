import SeparableBounds.Setting2.Witness
import SeparableBounds.Independence

/-!
# Setting II: the Fréchet results

> **Result 4** (`res:II_frechet_seq`). With `(L, M)` treated as sequential
> mediators, the expressions in `newfrech` are sharp bounds for `NDE(0,0,0)` under
> any randomization assumption, `totR2` or `eq:Rsw2` or `eq:Rjoint2`, known
> ordering `A, L, M, Y`, consistency and single-world independence `eq:SW2`.

> **Result 3** (`res:II_frechet_conf`). With `L` treated as an intermediate
> confounder and under the same assumptions, the Fréchet bounds for `NDE(0)` are
> identical to those presented in Tchetgen Tchetgen and Phiri (2014).

Result 4 is proved in full, for `NDE(1,1,1)` as well, under all three tiers.
It is Result 1 with the pair `(L, M)` as the mediator: four cells instead of
two.  The attaining law again has two independent blocks:
`(L(b), M(b, ·), Y(1-b, ·, ·))` and `(L(1-b), M(1-b, ·), Y(b, ·, ·))`.  In each,
`L` and the two `M(·, l)` are independent, and in the second the four
`Y(b, l, m)` depend on the mediators only through
`K = (L(1-b), M(1-b, L(1-b)))`.  This is the construction of Section
`app:frechet`, steps 1–4.

`eq:SW2` is `Y(a, l, m) ⫫ {M(a, l), L(a)}` (`SW2`).  It does not include
`M(a, l) ⫫ L(a)`, which is the separate predicate `ML2`.  The validity half does
not need `ML2`, because the mediator term `Pr{L(0) = l, M(0, l) = m}` is the
observed-data cell directly, by consistency.  The attaining laws satisfy it anyway
(`exists_swi2`), so Result 4 is sharp with or without it, as the last lines of the
supplement's proof say.

For Result 3 the validity half is proved here (`res3_mem`, `res3_tot_mem`,
`res3_sw_mem`).  Non-sharpness, the example of Section `app:frechet_conf`, is in
`SeparableBounds.Setting2.Result3Sharpness`.  The estimand is the marginal
`NDE(a*)`, with `L` at its natural value in each world, `ndeL`.  The bounds use
`Σ_l Pr(Y = 1 ∣ A = 1, M = m, L = l) Pr(L = l ∣ A = 1)` with the same
`cLo2`/`cHi2` convention for empty cells.
-/

namespace SeparableBounds
namespace Setting2

open Finset

variable {p : Bool → Bool → Bool → Bool → ℝ} {q : RT2 → ℝ}

/-! ## The program -/

/-- **Single-world independence `eq:SW2`**: `Y(a, l, m) ⫫ {M(a, l), L(a)}`.

The condition `M(a, l) ⫫ L(a)` is not part of it; that is `ML2` below.  The
validity proofs do not use `ML2`, and the laws attaining the bounds of Result 4
satisfy it (`exists_swi2`), so Result 4 is sharp with or without it. -/
def SW2 (q : RT2 → ℝ) : Prop :=
  ∀ a l m l' m' y, prob q (fun r => (r.L a = l' ∧ r.M a l = m') ∧ r.Y a m l = y)
    = prob q (fun r => r.L a = l' ∧ r.M a l = m') * prob q (fun r => r.Y a m l = y)

/-- `M(a, l) ⫫ L(a)`, which is not part of `eq:SW2`. -/
def ML2 (q : RT2 → ℝ) : Prop :=
  ∀ a l l' m', prob q (fun r => r.L a = l' ∧ r.M a l = m')
    = prob q (fun r => r.L a = l') * prob q (fun r => r.M a l = m')

/-- Fully-joint randomization, consistency and `eq:SW2`. -/
def FswiII (p : Bool → Bool → Bool → Bool → ℝ) : Set (RT2 → ℝ) := {q | q ∈ Fjoint2 p ∧ SW2 q}

lemma obs2_eq_prob (q : RT2 → ℝ) (a l m y : Bool) :
    obs2 q a l m y = prob q (fun r => r.L a = l ∧ r.M a l = m ∧ r.Y a m l = y) := by
  rw [prob_eq_sum_filter]; rfl

lemma probK2_eq (hq : q ∈ Fjoint2 p) (a l m : Bool) :
    prob q (fun r => r.L a = l ∧ r.M a l = m) = pK2 p a l m := by
  rw [prob_split (fun r => r.Y a m l), pK2]
  exact sum_congr rfl fun y _ => by
    rw [← Fj2_obs hq a l m y, obs2_eq_prob]; exact prob_congr fun r _ => and_assoc

/-- `Pr{Y(a_y, K(a)) = 1}` with `K(a) = (L(a), M(a, L(a)))`. -/
def crossT (aY a : Bool) (q : RT2 → ℝ) : ℝ :=
  prob q (fun r => r.Y aY (r.M a (r.L a)) (r.L a) = 𝟙)

lemma nde2_eq_crossT (hq : q ∈ Fjoint2 p) (a : Bool) :
    nde2 a a a q = crossT 𝟙 a q - crossT 𝟘 a q ∧ crossT a a q = pY2 p a := by
  have hobs := (FjointX2_subset_FpopX2 (pull2_mem hq)).1
  refine ⟨?_, ?_⟩
  · rw [← sde2_pull2 a a, sde2_eq_xcw2, xcw2_pull2, xcw2_pull2]; rfl
  · rw [← xcw2_diag hobs a, xcw2_pull2]; rfl

lemma theta2 (hq : q ∈ FswiII p) (a l m : Bool) :
    p a l m 𝟙 = pK2 p a l m * prob q (fun r => r.Y a m l = 𝟙) := by
  rw [← Fj2_obs hq.1 a l m 𝟙, obs2_eq_prob, ← probK2_eq hq.1, ← hq.2 a l m l m 𝟙]
  exact prob_congr fun r _ => and_assoc.symm

/-! ## Result 4: the bounds -/

/-- `Pr(Y = 1 ∣ A = a, L = l, M = m)`, or `0` where undefined. -/
noncomputable def cLo2 (p : Bool → Bool → Bool → Bool → ℝ) (a l m : Bool) : ℝ :=
  p a l m 𝟙 / pK2 p a l m

/-- `Pr(Y = 1 ∣ A = a, L = l, M = m)`, or `1` where undefined. -/
noncomputable def cHi2 (p : Bool → Bool → Bool → Bool → ℝ) (a l m : Bool) : ℝ :=
  if pK2 p a l m = 0 then 1 else p a l m 𝟙 / pK2 p a l m

/-- The lower limit of `newfrech` on `Pr{Y(b, K(1-b)) = 1}`. -/
noncomputable def seqMin (p : Bool → Bool → Bool → Bool → ℝ) (b : Bool) : ℝ :=
  ∑ l, ∑ m, max 0 (pK2 p (!b) l m + cLo2 p b l m - 1)

/-- The upper limit of `newfrech` on `Pr{Y(b, K(1-b)) = 1}`. -/
noncomputable def seqMax (p : Bool → Bool → Bool → Bool → ℝ) (b : Bool) : ℝ :=
  ∑ l, ∑ m, min (pK2 p (!b) l m) (cHi2 p b l m)

/-- The lower bound of `newfrech` on `NDE(a, a, a)`. -/
noncomputable def seqLB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => seqMin p 𝟙 - pY2 p 𝟘
  | 𝟙 => pY2 p 𝟙 - seqMax p 𝟘

/-- The upper bound of `newfrech` on `NDE(a, a, a)`. -/
noncomputable def seqUB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => seqMax p 𝟙 - pY2 p 𝟘
  | 𝟙 => pY2 p 𝟙 - seqMin p 𝟘

/-! ## Result 4: validity -/

theorem crossT_mem (hq : q ∈ FswiII p) (b : Bool) :
    seqMin p b ≤ crossT b (!b) q ∧ crossT b (!b) q ≤ seqMax p b := by
  have hj := hq.1
  have hn := Fj2_nonneg hj
  have hs := Fj2_sum_one hj
  have hsplit : crossT b (!b) q = ∑ l, ∑ m,
      prob q (fun r => (r.L (!b) = l ∧ r.M (!b) l = m) ∧ r.Y b m l = 𝟙) := by
    rw [crossT, prob_split (fun r => r.L (!b))]
    refine sum_congr rfl fun l _ => ?_
    rw [prob_split (fun r => r.M (!b) l)]
    refine sum_congr rfl fun m _ => prob_congr fun r _ => ?_
    constructor
    · rintro ⟨⟨h, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, h⟩
    · rintro ⟨⟨rfl, rfl⟩, h⟩; exact ⟨⟨h, rfl⟩, rfl⟩
  have hcell : ∀ l m, max 0 (pK2 p (!b) l m + cLo2 p b l m - 1)
      ≤ prob q (fun r => (r.L (!b) = l ∧ r.M (!b) l = m) ∧ r.Y b m l = 𝟙) ∧
      prob q (fun r => (r.L (!b) = l ∧ r.M (!b) l = m) ∧ r.Y b m l = 𝟙)
        ≤ min (pK2 p (!b) l m) (cHi2 p b l m) := fun l m =>
    frechet_cell hn hs (probK2_eq hj (!b) l m)
      (div_le_of_eq_mul (theta2 hq b l m) (prob_nonneg hn))
      (le_ite_div_of_eq_mul (theta2 hq b l m) (prob_le_one hn hs))
  rw [hsplit]
  exact ⟨sum_le_sum fun l _ => sum_le_sum fun m _ => (hcell l m).1,
    sum_le_sum fun l _ => sum_le_sum fun m _ => (hcell l m).2⟩

/-! ## Result 4: the attaining laws -/

/-- `M(·, l)` read off a mediator triple `(L, M(·, 0), M(·, 1))`. -/
def mof (l : Bool) (z : Bool × Bool × Bool) : Bool := if l then z.2.2 else z.2.1

/-- The composite mediator `K = (L, M(·, L))` of a mediator triple. -/
def zof (z : Bool × Bool × Bool) : Bool × Bool := (z.1, mof z.1 z)

/-- `Pr(L = l ∣ A = a)`. -/
def pL (p : Bool → Bool → Bool → Bool → ℝ) (a l : Bool) : ℝ := pK2 p a l 𝟘 + pK2 p a l 𝟙

/-- `Pr(M = 1 ∣ A = a, L = l)`, or `0` where undefined. -/
noncomputable def condM (p : Bool → Bool → Bool → Bool → ℝ) (a l : Bool) : ℝ :=
  pK2 p a l 𝟙 / pL p a l

/-- The world-`a` mediator triple, with `L(a)`, `M(a, 0)`, `M(a, 1)` independent. -/
noncomputable def kap (p : Bool → Bool → Bool → Bool → ℝ) (a : Bool)
    (z : Bool × Bool × Bool) : ℝ :=
  pL p a z.1 * bern (condM p a 𝟘) z.2.1 * bern (condM p a 𝟙) z.2.2

section Kap

variable (hp : IsObs2 p) (a : Bool)
include hp

lemma pK2_nonneg (l m : Bool) : 0 ≤ pK2 p a l m :=
  sum_nonneg fun _ _ => hp.nonneg _ _ _ _

lemma pL_total : pL p a 𝟘 + pL p a 𝟙 = 1 := by
  have := hp.total a; simp only [Fintype.sum_bool] at this; simp only [pL, pK2, Fintype.sum_bool]
  linarith

lemma pK2_total : ∑ x : Bool × Bool, pK2 p a x.1 x.2 = 1 := by
  rw [Fintype.sum_prod_type]; simpa [Fintype.sum_bool, pL, add_comm] using pL_total hp a

lemma pL_mul_bern (l m : Bool) : pL p a l * bern (condM p a l) m = pK2 p a l m := by
  have h0 := pK2_nonneg hp a l 𝟘; have h1 := pK2_nonneg hp a l 𝟙
  have e := mul_div_of_le h1 (show pK2 p a l 𝟙 ≤ pL p a l by simp [pL]; linarith)
  cases m
  · rw [bern_false, mul_sub, mul_one, show pL p a l * condM p a l = pK2 p a l 𝟙 from e]
    simp only [pL]; ring
  · exact e

lemma condM_unit (l : Bool) : 0 ≤ condM p a l ∧ condM p a l ≤ 1 :=
  div_mem_unit (pK2_nonneg hp a l 𝟙) (by simp [pL]; linarith [pK2_nonneg hp a l 𝟘])

lemma kap_nonneg (z : Bool × Bool × Bool) : 0 ≤ kap p a z := by
  have h0 := pK2_nonneg hp a z.1 𝟘
  have h1 := pK2_nonneg hp a z.1 𝟙
  have hL : 0 ≤ pL p a z.1 := by simp only [pL]; linarith
  exact mul_nonneg (mul_nonneg hL (bern_nonneg (condM_unit hp a _) _))
    (bern_nonneg (condM_unit hp a _) _)

omit hp in
lemma kap_LM (l' l m' : Bool) :
    (∑ z, if z.1 = l' ∧ mof l z = m' then kap p a z else 0) = pL p a l' * bern (condM p a l) m' := by
  cases l' <;> cases l <;> cases m' <;>
    simp [Fintype.sum_prod_type, kap, mof] <;> ring

omit hp in
lemma kap_L (l' : Bool) : (∑ z, if z.1 = l' then kap p a z else 0) = pL p a l' := by
  cases l' <;> simp [Fintype.sum_prod_type, kap] <;> ring

lemma kap_M (l m' : Bool) : (∑ z, if mof l z = m' then kap p a z else 0) = bern (condM p a l) m' := by
  have := pL_total hp a
  cases l <;> cases m' <;> simp [Fintype.sum_prod_type, kap, mof]
  · linear_combination (1 - condM p a 𝟘) * this
  · linear_combination condM p a 𝟘 * this
  · linear_combination (1 - condM p a 𝟙) * this
  · linear_combination condM p a 𝟙 * this

lemma kap_total : ∑ z, kap p a z = 1 := by
  have := pL_total hp a
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, kap, bern_true, bern_false]
  linear_combination this

lemma kap_zof (F : Bool × Bool → ℝ) :
    ∑ z, kap p a z * F (zof z) = ∑ x : Bool × Bool, pK2 p a x.1 x.2 * F x := by
  have h00 := pL_mul_bern hp a 𝟘 𝟘; have h01 := pL_mul_bern hp a 𝟘 𝟙
  have h10 := pL_mul_bern hp a 𝟙 𝟘; have h11 := pL_mul_bern hp a 𝟙 𝟙
  simp only [bern_true, bern_false] at h00 h01 h10 h11
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, kap, zof, mof, bern_true, bern_false,
    if_true, if_false, Bool.false_eq_true]
  linear_combination F (𝟘, 𝟘) * h00 + F (𝟘, 𝟙) * h01 + F (𝟙, 𝟘) * h10 + F (𝟙, 𝟙) * h11

end Kap

/-- The two blocks, assembled into a response type. -/
def emb2 (b : Bool) (u w : (Bool × Bool × Bool) × (Bool × Bool → Bool)) : RT2 where
  L := fun a => if a = b then u.1.1 else w.1.1
  M := fun a l => if a = b then mof l u.1 else mof l w.1
  Y := fun a m l => if a = b then w.2 (l, m) else u.2 (l, m)

lemma sum_ite_eq_single (P : Bool × Bool → ℝ) (x : Bool × Bool) (A B : ℝ) :
    ∑ x', P x' * (if x' = x then A else B) = P x * A + (∑ x', P x' - P x) * B := by
  have : ∀ x', P x' * (if x' = x then A else B) = P x' * B + if x' = x then P x' * (A - B) else 0 :=
    fun x' => by by_cases h : x' = x <;> (simp [h]; try ring)
  rw [sum_congr rfl fun x' _ => this x', sum_add_distrib, ← sum_mul, sum_ite_eq']
  simp; ring

/-- For any `θ_x = Pr{Y(b, x) = 1}` compatible with arm `b` and any `t_x` in the
four Fréchet intervals, some law in `FswiII` has
`Pr{K(1-b) = x, Y(b, x) = 1} = t_x`. -/
theorem exists_swi2 (hp : IsObs2 p) (b : Bool) (θ t : Bool × Bool → ℝ)
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 ∧ pK2 p b x.1 x.2 * θ x = p b x.1 x.2 𝟙)
    (ht : ∀ x, max 0 (pK2 p (!b) x.1 x.2 + θ x - 1) ≤ t x ∧
      t x ≤ min (pK2 p (!b) x.1 x.2) (θ x)) :
    ∃ q ∈ FswiII p, ML2 q ∧ crossT b (!b) q = ∑ x, t x := by
  set P : Bool × Bool → ℝ := fun x => pK2 p (!b) x.1 x.2 with hP
  set ρB : Bool × Bool → Bool × Bool × Bool → ℝ := fun x z =>
    if zof z = x then t x / P x else (θ x - t x) / (1 - P x) with hρB
  set A := cpl (kap p b) (fun (x : Bool × Bool) (_ : Bool × Bool × Bool) => p (!b) x.1 x.2 𝟙 / pK2 p (!b) x.1 x.2)
    with hA_def
  set B := cpl (kap p (!b)) ρB with hB_def
  have hP1 : ∑ x, P x = 1 := pK2_total hp (!b)
  have hcell : ∀ a l m y, p a l m y ≤ pK2 p a l m := fun a l m y => by
    have := hp.nonneg a l m 𝟘; have := hp.nonneg a l m 𝟙
    cases y <;> simp [pK2] <;> linarith
  have htA : ∀ x, 0 ≤ t x ∧ t x ≤ P x := fun x => by
    have h := ht x
    exact ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩
  have htB : ∀ x, 0 ≤ θ x - t x ∧ θ x - t x ≤ 1 - P x := fun x => by
    have h := ht x
    have := (le_max_right 0 (P x + θ x - 1)).trans h.1
    have := h.2.trans (min_le_right _ _)
    constructor <;> linarith
  have hρ : ∀ x z, 0 ≤ ρB x z ∧ ρB x z ≤ 1 := fun x z => by
    simp only [hρB]; split_ifs
    · exact div_mem_unit (htA x).1 (htA x).2
    · exact div_mem_unit (htB x).1 (htB x).2
  have hA0 : ∀ u, 0 ≤ A u := cpl_nonneg (kap_nonneg hp b) fun x _ =>
    div_mem_unit (hp.nonneg _ _ _ _) (hcell _ _ _ _)
  have hB0 : ∀ w, 0 ≤ B w := cpl_nonneg (kap_nonneg hp (!b)) hρ
  have hA1 : ∑ u, A u = 1 := by rw [hA_def, sum_cpl_total, kap_total hp]
  have hB1 : ∑ w, B w = 1 := by rw [hB_def, sum_cpl_total, kap_total hp]
  have hALM : ∀ l l' m', (∑ u, if u.1.1 = l' ∧ mof l u.1 = m' then A u else 0)
      = pL p b l' * bern (condM p b l) m' := fun l l' m' =>
    (sum_cpl_fst _ _ (fun z : Bool × Bool × Bool => z.1 = l' ∧ mof l z = m')).trans (kap_LM b l' l m')
  have hBLM : ∀ l l' m', (∑ w, if w.1.1 = l' ∧ mof l w.1 = m' then B w else 0)
      = pL p (!b) l' * bern (condM p (!b) l) m' := fun l l' m' =>
    (sum_cpl_fst _ _ (fun z : Bool × Bool × Bool => z.1 = l' ∧ mof l z = m')).trans (kap_LM (!b) l' l m')
  have hAL : ∀ l', (∑ u, if u.1.1 = l' then A u else 0) = pL p b l' := fun l' =>
    (sum_cpl_fst _ _ (fun z : Bool × Bool × Bool => z.1 = l')).trans (kap_L b l')
  have hBL : ∀ l', (∑ w, if w.1.1 = l' then B w else 0) = pL p (!b) l' := fun l' =>
    (sum_cpl_fst _ _ (fun z : Bool × Bool × Bool => z.1 = l')).trans (kap_L (!b) l')
  have hAM : ∀ l m', (∑ u, if mof l u.1 = m' then A u else 0) = bern (condM p b l) m' :=
    fun l m' => (sum_cpl_fst _ _ (fun z : Bool × Bool × Bool => mof l z = m')).trans (kap_M hp b l m')
  have hBM : ∀ l m', (∑ w, if mof l w.1 = m' then B w else 0) = bern (condM p (!b) l) m' :=
    fun l m' => (sum_cpl_fst _ _ (fun z : Bool × Bool × Bool => mof l z = m')).trans (kap_M hp (!b) l m')
  have hAY : ∀ x y, (∑ u, if u.2 x = y then A u else 0)
      = bern (p (!b) x.1 x.2 𝟙 / pK2 p (!b) x.1 x.2) y := fun x y => by
    have := sum_cpl (kap p b) (fun (x : Bool × Bool) (_ : Bool × Bool × Bool) => p (!b) x.1 x.2 𝟙 /
      pK2 p (!b) x.1 x.2) (fun _ => True) (fun _ => x) y
    simp only [true_and, if_true] at this
    rw [hA_def, this, ← sum_mul, kap_total hp, one_mul]
  have hBY : ∀ x y, (∑ w, if w.2 x = y then B w else 0) = bern (θ x) y := fun x y => by
    have := sum_cpl (kap p (!b)) ρB (fun _ => True) (fun _ => x) y
    simp only [true_and, if_true] at this
    rw [hB_def, this]
    have e := kap_zof hp (!b) (fun x' => bern (if x' = x then t x / P x
      else (θ x - t x) / (1 - P x)) y)
    simp only [hρB] at e ⊢
    rw [e]
    have hA' := mul_div_of_le (htA x).1 (htA x).2
    have hB' := mul_div_of_le (htB x).1 (htB x).2
    cases y
    · have : ∀ x', pK2 p (!b) x'.1 x'.2 * bern (if x' = x then t x / P x else
          (θ x - t x) / (1 - P x)) 𝟘
          = P x' - P x' * (if x' = x then t x / P x else (θ x - t x) / (1 - P x)) :=
        fun x' => by simp only [bern_false, hP]; split_ifs <;> ring
      rw [sum_congr rfl fun x' _ => this x', sum_sub_distrib, sum_ite_eq_single, hP1, hA', hB']
      simp only [bern_false]; ring
    · have : ∀ x', pK2 p (!b) x'.1 x'.2 * bern (if x' = x then t x / P x else
          (θ x - t x) / (1 - P x)) 𝟙
          = P x' * (if x' = x then t x / P x else (θ x - t x) / (1 - P x)) :=
        fun x' => by simp [hP]
      rw [sum_congr rfl fun x' _ => this x', sum_ite_eq_single, hP1, hA', hB']
      simp only [bern_true]; ring
  have hBc : (∑ w, if w.2 (zof w.1) = 𝟙 then B w else 0) = ∑ x, t x := by
    have := sum_cpl (kap p (!b)) ρB (fun _ => True) zof 𝟙
    simp only [true_and, if_true] at this
    rw [hB_def, this]
    have e := kap_zof hp (!b) (fun x' => t x' / P x')
    simp only [bern_true, hρB, if_true] at e ⊢
    rw [e]
    exact sum_congr rfl fun x _ => mul_div_of_le (htA x).1 (htA x).2
  set Q := blockLaw (emb2 b) A B with hQ_def
  have hor : ∀ a' : Bool, a' = b ∨ a' = !b := fun a' => by cases a' <;> cases b <;> simp
  refine ⟨Q, ⟨⟨blockLaw_nonneg hA0 hB0, by rw [sum_blockLaw, hA1, hB1, mul_one], ?_⟩,
    ?_⟩, ?_, ?_⟩
  · -- consistency, both arms
    intro a' l m y
    rw [obs2_eq_prob]
    rcases hor a' with rfl | rfl
    · rw [prob_blockLaw _ (fun u => u.1.1 = l ∧ mof l u.1 = m) (fun w => w.2 (l, m) = y)
        (by intro u w; simp [emb2, and_assoc]), hALM, hBY, pL_mul_bern hp]
      have hm := (hθ (l, m)).2.2
      have hs : pK2 p a' l m = p a' l m 𝟘 + p a' l m 𝟙 := by simp [pK2]; ring
      cases y
      · simp only [bern_false]; rw [mul_sub, mul_one, hm]; linarith
      · simpa using hm
    · rw [prob_blockLaw _ (fun u => u.2 (l, m) = y) (fun w => w.1.1 = l ∧ mof l w.1 = m)
        (by intro u w; cases b <;> simp [emb2, and_comm, and_assoc]), hAY, hBLM, pL_mul_bern hp]
      have hm := mul_div_of_le (hp.nonneg (!b) l m 𝟙) (hcell (!b) l m 𝟙)
      have hs : pK2 p (!b) l m = p (!b) l m 𝟘 + p (!b) l m 𝟙 := by simp [pK2]; ring
      cases y
      · simp only [bern_false]; rw [sub_mul, one_mul, mul_comm, hm]; linarith
      · simp only [bern_true]; rw [mul_comm, hm]
  · -- `Y(a, l, m) ⫫ {L(a), M(a, l)}`
    intro a' l m l' m' y
    rcases hor a' with rfl | rfl
    · rw [prob_blockLaw _ (fun u => u.1.1 = l' ∧ mof l u.1 = m') (fun w => w.2 (l, m) = y)
          (by intro u w; simp [emb2]),
        prob_blockLaw _ (fun u => u.1.1 = l' ∧ mof l u.1 = m') (fun _ => True)
          (by intro u w; simp [emb2]),
        prob_blockLaw _ (fun _ => True) (fun w => w.2 (l, m) = y) (by intro u w; simp [emb2])]
      simp only [if_true, hA1, hB1]; ring
    · rw [prob_blockLaw _ (fun u => u.2 (l, m) = y) (fun w => w.1.1 = l' ∧ mof l w.1 = m')
          (by intro u w; cases b <;> simp [emb2, and_comm]),
        prob_blockLaw _ (fun _ => True) (fun w => w.1.1 = l' ∧ mof l w.1 = m')
          (by intro u w; cases b <;> simp [emb2]),
        prob_blockLaw _ (fun u => u.2 (l, m) = y) (fun _ => True)
          (by intro u w; cases b <;> simp [emb2])]
      simp only [if_true, hA1, hB1]; ring
  · -- `M(a, l) ⫫ L(a)`
    intro a' l l' m'
    rcases hor a' with rfl | rfl
    · rw [prob_blockLaw _ (fun u => u.1.1 = l' ∧ mof l u.1 = m') (fun _ => True)
          (by intro u w; simp [emb2]),
        prob_blockLaw _ (fun u => u.1.1 = l') (fun _ => True) (by intro u w; simp [emb2]),
        prob_blockLaw _ (fun u => mof l u.1 = m') (fun _ => True) (by intro u w; simp [emb2])]
      simp only [if_true, hB1, hALM, hAL, hAM]; ring
    · rw [prob_blockLaw _ (fun _ => True) (fun w => w.1.1 = l' ∧ mof l w.1 = m')
          (by intro u w; cases b <;> simp [emb2]),
        prob_blockLaw _ (fun _ => True) (fun w => w.1.1 = l') (by intro u w; cases b <;> simp [emb2]),
        prob_blockLaw _ (fun _ => True) (fun w => mof l w.1 = m')
          (by intro u w; cases b <;> simp [emb2])]
      simp only [if_true, hA1, hBLM, hBL, hBM]; ring
  · -- the cross-world term
    rw [crossT, prob_blockLaw _ (fun _ => True) (fun w => w.2 (zof w.1) = 𝟙)
      (by intro u w; cases b <;> simp [emb2, zof]), hBc]
    simp [hA1]

lemma cLo2_spec (hp : IsObs2 p) (a : Bool) (x : Bool × Bool) :
    0 ≤ cLo2 p a x.1 x.2 ∧ cLo2 p a x.1 x.2 ≤ 1 ∧
      pK2 p a x.1 x.2 * cLo2 p a x.1 x.2 = p a x.1 x.2 𝟙 := by
  have hc : p a x.1 x.2 𝟙 ≤ pK2 p a x.1 x.2 := by
    simp [pK2]; linarith [hp.nonneg a x.1 x.2 𝟘]
  exact ⟨(div_mem_unit (hp.nonneg _ _ _ _) hc).1, (div_mem_unit (hp.nonneg _ _ _ _) hc).2,
    mul_div_of_le (hp.nonneg _ _ _ _) hc⟩

lemma cHi2_spec (hp : IsObs2 p) (a : Bool) (x : Bool × Bool) :
    0 ≤ cHi2 p a x.1 x.2 ∧ cHi2 p a x.1 x.2 ≤ 1 ∧
      pK2 p a x.1 x.2 * cHi2 p a x.1 x.2 = p a x.1 x.2 𝟙 := by
  by_cases h : pK2 p a x.1 x.2 = 0
  · have : p a x.1 x.2 𝟙 ≤ pK2 p a x.1 x.2 := by simp [pK2]; linarith [hp.nonneg a x.1 x.2 𝟘]
    have := hp.nonneg a x.1 x.2 𝟙
    simp only [cHi2, h, if_true, zero_mul]; exact ⟨by norm_num, le_refl _, by linarith⟩
  · simp only [cHi2, h, if_false]; exact cLo2_spec hp a x

lemma pK2_le_one (hp : IsObs2 p) (a : Bool) (x : Bool × Bool) : pK2 p a x.1 x.2 ≤ 1 := by
  have := pK2_total hp a
  rw [← this]
  exact single_le_sum (f := fun x : Bool × Bool => pK2 p a x.1 x.2)
    (fun x _ => pK2_nonneg hp a x.1 x.2) (mem_univ x)

lemma seq_attain_min (hp : IsObs2 p) (b : Bool) :
    ∃ q ∈ FswiII p, crossT b (!b) q = seqMin p b := by
  obtain ⟨q, hq, -, hv⟩ := exists_swi2 hp b (fun x => cLo2 p b x.1 x.2)
    (fun x => max 0 (pK2 p (!b) x.1 x.2 + cLo2 p b x.1 x.2 - 1)) (cLo2_spec hp b)
    (fun x => ⟨le_refl _, le_min
      (max_le (pK2_nonneg hp _ _ _) (by linarith [(cLo2_spec hp b x).2.1]))
      (max_le (cLo2_spec hp b x).1 (by linarith [pK2_le_one hp (!b) x]))⟩)
  exact ⟨q, hq, by rw [hv, seqMin, Fintype.sum_prod_type]⟩

lemma seq_attain_max (hp : IsObs2 p) (b : Bool) :
    ∃ q ∈ FswiII p, crossT b (!b) q = seqMax p b := by
  obtain ⟨q, hq, -, hv⟩ := exists_swi2 hp b (fun x => cHi2 p b x.1 x.2)
    (fun x => min (pK2 p (!b) x.1 x.2) (cHi2 p b x.1 x.2)) (cHi2_spec hp b)
    (fun x => ⟨max_le (le_min (pK2_nonneg hp _ _ _) (cHi2_spec hp b x).1)
      (le_min (by linarith [(cHi2_spec hp b x).2.1])
        (by linarith [pK2_le_one hp (!b) x])), le_refl _⟩)
  exact ⟨q, hq, by rw [hv, seqMax, Fintype.sum_prod_type]⟩

/-! ## Result 4 -/

/-- **Result 4, lower bound**, fully-joint tier: under consistency and `eq:SW2`,
the sharp lower bound on `NDE(a, a, a)` is the lower expression of `newfrech`. -/
theorem res4_isLeast (hp : IsObs2 p) (a : Bool) :
    IsLeast {t | ∃ q ∈ FswiII p, nde2 a a a q = t} (seqLB p a) := by
  refine ⟨?_, ?_⟩
  · cases a
    · obtain ⟨q, hq, hv⟩ := seq_attain_min hp 𝟙
      obtain ⟨h1, h2⟩ := nde2_eq_crossT hq.1 𝟘
      exact ⟨q, hq, by rw [h1, h2, seqLB, ← hv]; rfl⟩
    · obtain ⟨q, hq, hv⟩ := seq_attain_max hp 𝟘
      obtain ⟨h1, h2⟩ := nde2_eq_crossT hq.1 𝟙
      exact ⟨q, hq, by rw [h1, h2, seqLB, ← hv]; rfl⟩
  · rintro t ⟨q, hq, rfl⟩
    cases a
    · obtain ⟨h1, h2⟩ := nde2_eq_crossT hq.1 𝟘
      have h := (crossT_mem hq 𝟙).1
      rw [h1, h2, seqLB]; exact sub_le_sub_right h _
    · obtain ⟨h1, h2⟩ := nde2_eq_crossT hq.1 𝟙
      have h := (crossT_mem hq 𝟘).2
      rw [h1, h2, seqLB]; exact sub_le_sub_left h _

/-- **Result 4, upper bound**, fully-joint tier. -/
theorem res4_isGreatest (hp : IsObs2 p) (a : Bool) :
    IsGreatest {t | ∃ q ∈ FswiII p, nde2 a a a q = t} (seqUB p a) := by
  refine ⟨?_, ?_⟩
  · cases a
    · obtain ⟨q, hq, hv⟩ := seq_attain_max hp 𝟙
      obtain ⟨h1, h2⟩ := nde2_eq_crossT hq.1 𝟘
      exact ⟨q, hq, by rw [h1, h2, seqUB, ← hv]; rfl⟩
    · obtain ⟨q, hq, hv⟩ := seq_attain_min hp 𝟘
      obtain ⟨h1, h2⟩ := nde2_eq_crossT hq.1 𝟙
      exact ⟨q, hq, by rw [h1, h2, seqUB, ← hv]; rfl⟩
  · rintro t ⟨q, hq, rfl⟩
    cases a
    · obtain ⟨h1, h2⟩ := nde2_eq_crossT hq.1 𝟘
      have h := (crossT_mem hq 𝟙).2
      rw [h1, h2, seqUB]; exact sub_le_sub_right h _
    · obtain ⟨h1, h2⟩ := nde2_eq_crossT hq.1 𝟙
      have h := (crossT_mem hq 𝟘).1
      rw [h1, h2, seqUB]; exact sub_le_sub_left h _

/-! ## The weaker randomization tiers -/

/-- Total randomization `totR2`, consistency and `eq:SW2` on the `π`-mixture. -/
def FtotSWII (p : Bool → Bool → Bool → Bool → ℝ) (lam : ℝ) : Set ((RT2 → ℝ) × (RT2 → ℝ)) :=
  {qq | qq ∈ Ftot2 p ∧ SW2 (mix2 lam qq)}

/-- Partial-joint randomization `eq:Rsw2`, consistency and `eq:SW2`. -/
def FswSWII (p : Bool → Bool → Bool → Bool → ℝ) (lam : ℝ) : Set ((RT2 → ℝ) × (RT2 → ℝ)) :=
  {qq | qq ∈ Fsw2 p ∧ SW2 (mix2 lam qq)}

lemma diag_mem_Fsw2 (hq : q ∈ Fjoint2 p) : (q, q) ∈ Fsw2 p :=
  ⟨Fj2_nonneg hq, Fj2_nonneg hq, Fj2_sum_one hq, Fj2_sum_one hq,
    fun l m y => Fj2_obs hq 𝟘 l m y, fun l m y => Fj2_obs hq 𝟙 l m y, fun _ _ _ _ _ _ => rfl⟩

theorem mix2_image_FswSWII {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mix2 lam '' FswSWII p lam = FswiII p := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨qq, ⟨h, hs⟩, rfl⟩
    exact ⟨(mix2_image_Fsw2 hlam).subset ⟨qq, h, rfl⟩, hs⟩
  · intro q ⟨hq, hs⟩
    have hd : mix2 lam (q, q) = q := mixOf_diag lam q
    exact ⟨(q, q), ⟨diag_mem_Fsw2 hq, by rw [hd]; exact hs⟩, hd⟩

theorem mix2_image_FtotSWII {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mix2 lam '' FtotSWII p lam = FswiII p := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨qq, ⟨h, hs⟩, rfl⟩
    exact ⟨(mix2_image_Ftot2 hlam).subset ⟨qq, h, rfl⟩, hs⟩
  · intro q ⟨hq, hs⟩
    have hd : mix2 lam (q, q) = q := mixOf_diag lam q
    exact ⟨(q, q), ⟨Fsw2_subset_Ftot2 (diag_mem_Fsw2 hq), by rw [hd]; exact hs⟩, hd⟩

theorem totSWII_values_eq (g : (RT2 → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ FtotSWII p lam, g (mix2 lam qq) = t} = {t | ∃ q ∈ FswiII p, g q = t} :=
  values_eq_of_mixOf_image (mix2_image_FtotSWII hlam) g

theorem swSWII_values_eq (g : (RT2 → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ FswSWII p lam, g (mix2 lam qq) = t} = {t | ∃ q ∈ FswiII p, g q = t} :=
  values_eq_of_mixOf_image (mix2_image_FswSWII hlam) g

/-- **Result 4 under total randomization, lower bound.** -/
theorem res4_tot_isLeast (hp : IsObs2 p) (a : Bool) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ FtotSWII p lam, nde2 a a a (mix2 lam qq) = t} (seqLB p a) := by
  rw [totSWII_values_eq (nde2 a a a) hlam]; exact res4_isLeast hp a

/-- **Result 4 under total randomization, upper bound.** -/
theorem res4_tot_isGreatest (hp : IsObs2 p) (a : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ FtotSWII p lam, nde2 a a a (mix2 lam qq) = t} (seqUB p a) := by
  rw [totSWII_values_eq (nde2 a a a) hlam]; exact res4_isGreatest hp a

/-- **Result 4 under partial-joint randomization, lower bound.** -/
theorem res4_sw_isLeast (hp : IsObs2 p) (a : Bool) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ FswSWII p lam, nde2 a a a (mix2 lam qq) = t} (seqLB p a) := by
  rw [swSWII_values_eq (nde2 a a a) hlam]; exact res4_isLeast hp a

/-- **Result 4 under partial-joint randomization, upper bound.** -/
theorem res4_sw_isGreatest (hp : IsObs2 p) (a : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ FswSWII p lam, nde2 a a a (mix2 lam qq) = t} (seqUB p a) := by
  rw [swSWII_values_eq (nde2 a a a) hlam]; exact res4_isGreatest hp a

/-! ## Result 3: `L` as an intermediate confounder -/

/-- The natural direct effect `NDE(a*)` of `eq:NDE` with `L` marginalized: `L`
takes its natural value in each world, `Y(a, m) = Y(a, L(a), m)` and
`M(a*) = M(a*, L(a*))`. -/
def ndeL (astar : Bool) (q : RT2 → ℝ) : ℝ :=
  prob q (fun r => r.Y 𝟙 (r.M astar (r.L astar)) (r.L 𝟙) = 𝟙)
    - prob q (fun r => r.Y 𝟘 (r.M astar (r.L astar)) (r.L 𝟘) = 𝟙)

/-- `Pr(M = m ∣ A = a)`. -/
def pM2 (p : Bool → Bool → Bool → Bool → ℝ) (a m : Bool) : ℝ := ∑ l, pK2 p a l m

/-- The Tchetgen Tchetgen–Phiri lower limit on `Pr{Y(b, L(b), M(1-b)) = 1}`. -/
noncomputable def ttMin (p : Bool → Bool → Bool → Bool → ℝ) (b : Bool) : ℝ :=
  ∑ m, max 0 (pM2 p (!b) m + ∑ l, pL p b l * cLo2 p b l m - 1)

/-- The Tchetgen Tchetgen–Phiri upper limit on `Pr{Y(b, L(b), M(1-b)) = 1}`. -/
noncomputable def ttMax (p : Bool → Bool → Bool → Bool → ℝ) (b : Bool) : ℝ :=
  ∑ m, min (pM2 p (!b) m) (∑ l, pL p b l * cHi2 p b l m)

/-- The Tchetgen Tchetgen–Phiri lower bound on `NDE(a*)`. -/
noncomputable def ttLB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => ttMin p 𝟙 - pY2 p 𝟘
  | 𝟙 => pY2 p 𝟙 - ttMax p 𝟘

/-- The Tchetgen Tchetgen–Phiri upper bound on `NDE(a*)`. -/
noncomputable def ttUB (p : Bool → Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => ttMax p 𝟙 - pY2 p 𝟘
  | 𝟙 => pY2 p 𝟙 - ttMin p 𝟘

lemma probY_natL (hq : q ∈ FswiII p) (b m : Bool) :
    prob q (fun r => r.Y b m (r.L b) = 𝟙) = ∑ l, pL p b l * prob q (fun r => r.Y b m l = 𝟙) := by
  rw [prob_split (fun r => r.L b)]
  refine sum_congr rfl fun l _ => ?_
  rw [prob_split (fun r => r.M b l), pL, add_mul, Fintype.sum_bool, add_comm]
  congr 1
  · rw [← probK2_eq hq.1, ← hq.2 b l m l 𝟘 𝟙]
    refine prob_congr fun r _ => ⟨fun ⟨⟨h, hl⟩, hm⟩ => ⟨⟨hl, hm⟩, by rw [← hl]; exact h⟩,
      fun ⟨⟨hl, hm⟩, h⟩ => ⟨⟨by rw [hl]; exact h, hl⟩, hm⟩⟩
  · rw [← probK2_eq hq.1, ← hq.2 b l m l 𝟙 𝟙]
    refine prob_congr fun r _ => ⟨fun ⟨⟨h, hl⟩, hm⟩ => ⟨⟨hl, hm⟩, by rw [← hl]; exact h⟩,
      fun ⟨⟨hl, hm⟩, h⟩ => ⟨⟨by rw [hl]; exact h, hl⟩, hm⟩⟩

theorem crossL_mem (hp : IsObs2 p) (hq : q ∈ FswiII p) (b : Bool) :
    ttMin p b ≤ prob q (fun r => r.Y b (r.M (!b) (r.L (!b))) (r.L b) = 𝟙) ∧
      prob q (fun r => r.Y b (r.M (!b) (r.L (!b))) (r.L b) = 𝟙) ≤ ttMax p b := by
  have hj := hq.1
  have hn := Fj2_nonneg hj
  have hs := Fj2_sum_one hj
  have hsplit : prob q (fun r => r.Y b (r.M (!b) (r.L (!b))) (r.L b) = 𝟙)
      = ∑ m, prob q (fun r => r.M (!b) (r.L (!b)) = m ∧ r.Y b m (r.L b) = 𝟙) := by
    rw [prob_split (fun r => r.M (!b) (r.L (!b)))]
    refine sum_congr rfl fun m _ => prob_congr fun r _ => ?_
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
  have hE : ∀ m, prob q (fun r => r.M (!b) (r.L (!b)) = m) = pM2 p (!b) m := fun m => by
    rw [prob_split (fun r => r.L (!b)), pM2]
    refine sum_congr rfl fun l _ => ?_
    rw [← probK2_eq hj]
    exact prob_congr fun r _ => ⟨fun ⟨h, hl⟩ => ⟨hl, by rw [← hl]; exact h⟩,
      fun ⟨hl, h⟩ => ⟨by rw [hl]; exact h, hl⟩⟩
  have hF : ∀ m, (∑ l, pL p b l * cLo2 p b l m) ≤ prob q (fun r => r.Y b m (r.L b) = 𝟙) ∧
      prob q (fun r => r.Y b m (r.L b) = 𝟙) ≤ ∑ l, pL p b l * cHi2 p b l m := fun m => by
    rw [probY_natL hq]
    have hpL : ∀ l, 0 ≤ pL p b l := fun l => by
      simp only [pL]; linarith [pK2_nonneg hp b l 𝟘, pK2_nonneg hp b l 𝟙]
    exact ⟨sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (div_le_of_eq_mul (theta2 hq b l m) (prob_nonneg hn)) (hpL l),
      sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (le_ite_div_of_eq_mul (theta2 hq b l m) (prob_le_one hn hs)) (hpL l)⟩
  rw [hsplit]
  exact ⟨sum_le_sum fun m _ => (frechet_cell hn hs (hE m) (hF m).1 (hF m).2).1,
    sum_le_sum fun m _ => (frechet_cell hn hs (hE m) (hF m).1 (hF m).2).2⟩

/-- **Result 3**, validity: under consistency and `eq:SW2`, the Tchetgen
Tchetgen–Phiri bounds hold for the marginal `NDE(a*)`. -/
theorem res3_mem (hp : IsObs2 p) (hq : q ∈ FswiII p) (astar : Bool) :
    ttLB p astar ≤ ndeL astar q ∧ ndeL astar q ≤ ttUB p astar := by
  cases astar
  · have h := crossL_mem hp hq 𝟙
    have hd := (nde2_eq_crossT hq.1 𝟘).2
    simp only [Bool.not_true] at h
    rw [crossT] at hd
    rw [ndeL, hd, ttLB, ttUB]
    exact ⟨sub_le_sub_right h.1 _, sub_le_sub_right h.2 _⟩
  · have h := crossL_mem hp hq 𝟘
    have hd := (nde2_eq_crossT hq.1 𝟙).2
    simp only [Bool.not_false] at h
    rw [crossT] at hd
    rw [ndeL, hd, ttLB, ttUB]
    exact ⟨sub_le_sub_left h.2 _, sub_le_sub_left h.1 _⟩

/-- **Result 3 under total randomization**, validity. -/
theorem res3_tot_mem (hp : IsObs2 p) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {qq : (RT2 → ℝ) × (RT2 → ℝ)} (hqq : qq ∈ FtotSWII p lam) (astar : Bool) :
    ttLB p astar ≤ ndeL astar (mix2 lam qq) ∧ ndeL astar (mix2 lam qq) ≤ ttUB p astar :=
  res3_mem hp ((mix2_image_FtotSWII hlam).subset ⟨qq, hqq, rfl⟩) astar

/-- **Result 3 under partial-joint randomization**, validity. -/
theorem res3_sw_mem (hp : IsObs2 p) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {qq : (RT2 → ℝ) × (RT2 → ℝ)} (hqq : qq ∈ FswSWII p lam) (astar : Bool) :
    ttLB p astar ≤ ndeL astar (mix2 lam qq) ∧ ndeL astar (mix2 lam qq) ≤ ttUB p astar :=
  res3_mem hp ((mix2_image_FswSWII hlam).subset ⟨qq, hqq, rfl⟩) astar

end Setting2
end SeparableBounds
