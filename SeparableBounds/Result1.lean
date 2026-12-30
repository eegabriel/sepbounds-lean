import SeparableBounds.Randomization
import SeparableBounds.Independence

/-!
# Result 1: the Fréchet bounds of Robins and Richardson (2011)

> **Result 1** (`res:I_frechet`). Under the assumptions of consistency, known
> `A, M, Y` ordering, total randomization `totR1`, and single-world independence
> `eq:SWI`, the Fréchet bounds on `NDE(0)` are identical to those derived in
> Robins and Richardson (2011) and are sharp.

Table `tab:bounds_settingI` claims the bounds under each of the three
randomization tiers.  All three are proved here, for `NDE(1)` as well as `NDE(0)`
(Section `app:frechet_I`).

The bounds are stated with `c_m = Pr(Y = 1 ∣ A = 1, M = m)` replaced by `cLo`
in the lower limit and `cHi` in the upper.  The two agree when
`Pr(M = m ∣ A = 1) > 0`.  When that probability is `0`, `c_m` is not identified
and they are `0` and `1`, as the last paragraph of the section prescribes.

*Validity* (`cw_swi_mem`) is the Fréchet step applied to each summand of
`Pr{Y(1, M(0)) = 1} = Σ_m Pr{M(0) = m, Y(1, m) = 1}`.  *Sharpness* follows the
supplement's construction, regrouped into two independent blocks:
`(M(a), Y(1-a, ·))` and `(M(1-a), Y(a, ·))`.  Every single-world pair has one
member in each block, so `eq:SWI` holds by construction.  Within the second
block, `Y(a, 0)` and `Y(a, 1)` are conditionally independent given `M(1-a)`,
with the conditional laws of step 4 of the supplement.
-/

namespace SeparableBounds

open Finset

variable {p : Bool → Bool → Bool → ℝ} {q : RT → ℝ}

/-! ## The program -/

/-- **Single-world independence `eq:SWI`**: `Y(a, m) ⫫ M(a)` for each `a`, `m`. -/
def SWI (q : RT → ℝ) : Prop :=
  ∀ a m m' y, prob q (fun r => r.M a = m' ∧ r.Y a m = y)
    = prob q (fun r => r.M a = m') * prob q (fun r => r.Y a m = y)

/-- Fully-joint randomization, consistency and `eq:SWI`. -/
def FswiI (p : Bool → Bool → Bool → ℝ) : Set (RT → ℝ) := {q | q ∈ Fjoint p ∧ SWI q}

lemma obs_eq_prob (q : RT → ℝ) (a m y : Bool) :
    obs q a m y = prob q (fun r => r.M a = m ∧ r.Y a m = y) := by
  rw [prob_eq_sum_filter]; rfl

lemma probM_eq (hq : q ∈ Fjoint p) (a m : Bool) : prob q (fun r => r.M a = m) = pM p a m := by
  rw [prob_split (fun r => r.Y a m), pM]
  exact sum_congr rfl fun y _ => by rw [← Fj_obs hq a m y, obs_eq_prob]

lemma cw_eq_prob (a a' : Bool) (q : RT → ℝ) : cw a a' q = prob q (fun r => r.Y a (r.M a') = 𝟙) := by
  simp only [cw, cwCoeff, prob, ite_mul, one_mul, zero_mul]

lemma cell_le_pM (hp : IsObs p) (a m y : Bool) : p a m y ≤ pM p a m := by
  have h0 := hp.nonneg a m 𝟘; have h1 := hp.nonneg a m 𝟙
  cases y <;> simp [pM] <;> linarith

lemma pM_le_one (hp : IsObs p) (a m : Bool) : pM p a m ≤ 1 := by
  have := pM_add_pM hp a; have h0 := pM_nonneg hp a 𝟘; have h1 := pM_nonneg hp a 𝟙
  cases m <;> linarith

/-! ## The bounds -/

/-- `Pr(Y = 1 ∣ A = a, M = m)`, or `0` where undefined: the lower-limit value. -/
noncomputable def cLo (p : Bool → Bool → Bool → ℝ) (a m : Bool) : ℝ := p a m 𝟙 / pM p a m

/-- `Pr(Y = 1 ∣ A = a, M = m)`, or `1` where undefined: the upper-limit value. -/
noncomputable def cHi (p : Bool → Bool → Bool → ℝ) (a m : Bool) : ℝ :=
  if pM p a m = 0 then 1 else p a m 𝟙 / pM p a m

/-- The lower Fréchet limit on `Pr{Y(a, M(1-a)) = 1}`. -/
noncomputable def rrMin (p : Bool → Bool → Bool → ℝ) (a : Bool) : ℝ :=
  ∑ m, max 0 (pM p (!a) m + cLo p a m - 1)

/-- The upper Fréchet limit on `Pr{Y(a, M(1-a)) = 1}`. -/
noncomputable def rrMax (p : Bool → Bool → Bool → ℝ) (a : Bool) : ℝ :=
  ∑ m, min (pM p (!a) m) (cHi p a m)

/-- The Robins–Richardson lower bound on `NDE(a*)`. -/
noncomputable def rrLB (p : Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => rrMin p 𝟙 - pY p 𝟘
  | 𝟙 => pY p 𝟙 - rrMax p 𝟘

/-- The Robins–Richardson upper bound on `NDE(a*)`. -/
noncomputable def rrUB (p : Bool → Bool → Bool → ℝ) : Bool → ℝ
  | 𝟘 => rrMax p 𝟙 - pY p 𝟘
  | 𝟙 => pY p 𝟙 - rrMin p 𝟘

/-! ## Validity -/

theorem cw_swi_mem (hq : q ∈ FswiI p) (a : Bool) :
    rrMin p a ≤ cw a (!a) q ∧ cw a (!a) q ≤ rrMax p a := by
  obtain ⟨hj, hswi⟩ := hq
  have hn := Fj_nonneg hj
  have hs := Fj_sum_one hj
  have hsplit : cw a (!a) q = ∑ m, prob q (fun r => r.M (!a) = m ∧ r.Y a m = 𝟙) := by
    rw [cw_eq_prob, prob_split (fun r => r.M (!a))]
    refine sum_congr rfl fun m _ => prob_congr fun r _ => ?_
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
  have hcell : ∀ m, max 0 (pM p (!a) m + cLo p a m - 1)
      ≤ prob q (fun r => r.M (!a) = m ∧ r.Y a m = 𝟙) ∧
      prob q (fun r => r.M (!a) = m ∧ r.Y a m = 𝟙) ≤ min (pM p (!a) m) (cHi p a m) := by
    intro m
    have hθ : p a m 𝟙 = pM p a m * prob q (fun r => r.Y a m = 𝟙) := by
      rw [← Fj_obs hj a m 𝟙, obs_eq_prob, hswi a m m 𝟙, probM_eq hj]
    exact frechet_cell hn hs (probM_eq hj (!a) m) (div_le_of_eq_mul hθ (prob_nonneg hn))
      (le_ite_div_of_eq_mul hθ (prob_le_one hn hs))
  rw [hsplit]
  exact ⟨sum_le_sum fun m _ => (hcell m).1, sum_le_sum fun m _ => (hcell m).2⟩

/-! ## The attaining laws -/

/-- Block `(M(a), Y(1-a, ·))` and block `(M(1-a), Y(a, ·))`, assembled. -/
def emb1 (a : Bool) (u w : Bool × (Bool → Bool)) : RT :=
  ⟨fun a' => if a' = a then u.1 else w.1, fun a' m => if a' = a then w.2 m else u.2 m⟩

/-- For any `θ_m = Pr{Y(a, m) = 1}` compatible with arm `a`, and any `t_m` in the
Fréchet intervals, some law in `FswiI` has `Pr{M(1-a) = m, Y(a, m) = 1} = t_m`. -/
theorem exists_swi (hp : IsObs p) (a : Bool) (θ t : Bool → ℝ)
    (hθ : ∀ m, 0 ≤ θ m ∧ θ m ≤ 1 ∧ pM p a m * θ m = p a m 𝟙)
    (ht : ∀ m, max 0 (pM p (!a) m + θ m - 1) ≤ t m ∧ t m ≤ min (pM p (!a) m) (θ m)) :
    ∃ q ∈ FswiI p, cw a (!a) q = ∑ m, t m := by
  set s : Bool → Bool → ℝ := fun m j => if j = m then t m else θ m - t m with hs_def
  set A := cpl (fun x => pM p a x) (fun m (_ : Bool) => p (!a) m 𝟙 / pM p (!a) m) with hA_def
  set B := cpl (fun j => pM p (!a) j) (fun m j => s m j / pM p (!a) j) with hB_def
  have hpM := pM_add_pM hp (!a)
  have hs : ∀ m j, 0 ≤ s m j ∧ s m j ≤ pM p (!a) j := by
    intro m j
    have h1 := ht m; have h2 := hθ m
    have h3 := le_max_left 0 (pM p (!a) m + θ m - 1)
    have h4 := le_max_right 0 (pM p (!a) m + θ m - 1)
    have h5 := min_le_left (pM p (!a) m) (θ m); have h6 := min_le_right (pM p (!a) m) (θ m)
    by_cases hj : j = m
    · subst hj; simp only [hs_def, if_true]; constructor <;> linarith
    · have : j = !m := by cases j <;> cases m <;> simp_all
      subst this
      simp only [hs_def, hj, if_false]
      cases m <;> simp only [Bool.not_true, Bool.not_false] at hpM ⊢ <;> constructor <;> linarith
  have hκA : ∀ x, 0 ≤ pM p a x := pM_nonneg hp a
  have hκB : ∀ x, 0 ≤ pM p (!a) x := pM_nonneg hp (!a)
  have hA0 : ∀ u, 0 ≤ A u := cpl_nonneg hκA fun m _ =>
    div_mem_unit (hp.nonneg _ _ _) (cell_le_pM hp _ _ _)
  have hB0 : ∀ w, 0 ≤ B w := cpl_nonneg hκB fun m j => div_mem_unit (hs m j).1 (hs m j).2
  have hA1 : ∑ u, A u = 1 := by
    rw [hA_def, sum_cpl_total, Fintype.sum_bool]; linarith [pM_add_pM hp a]
  have hB1 : ∑ w, B w = 1 := by
    rw [hB_def, sum_cpl_total, Fintype.sum_bool]; linarith
  have hAM : ∀ x, (∑ u, if u.1 = x then A u else 0) = pM p a x := fun x =>
    (sum_cpl_fst _ _ (fun z => z = x)).trans (by simp)
  have hBM : ∀ j, (∑ w, if w.1 = j then B w else 0) = pM p (!a) j := fun j =>
    (sum_cpl_fst _ _ (fun z => z = j)).trans (by simp)
  have hAY : ∀ m y, (∑ u, if u.2 m = y then A u else 0)
      = bern (p (!a) m 𝟙 / pM p (!a) m) y := fun m y => by
    have := sum_cpl (fun x => pM p a x) (fun m (_ : Bool) => p (!a) m 𝟙 / pM p (!a) m)
      (fun _ => True) (fun _ => m) y
    simp only [true_and, if_true] at this
    rw [hA_def, this, ← sum_mul, Fintype.sum_bool]
    rw [add_comm, pM_add_pM hp a, one_mul]
  have hBY : ∀ m y, (∑ w, if w.2 m = y then B w else 0) = bern (θ m) y := fun m y => by
    have := sum_cpl (fun j => pM p (!a) j) (fun m j => s m j / pM p (!a) j)
      (fun _ => True) (fun _ => m) y
    simp only [true_and, if_true] at this
    rw [hB_def, this]
    have e : ∀ j, pM p (!a) j * (s m j / pM p (!a) j) = s m j :=
      fun j => mul_div_of_le (hs m j).1 (hs m j).2
    cases y
    · simp only [bern_false, mul_sub, mul_one, e, Fintype.sum_bool]
      cases m <;> simp [hs_def] <;> linarith
    · simp only [bern_true, e, Fintype.sum_bool]
      cases m <;> simp [hs_def]
  have hBc : (∑ w, if w.2 w.1 = 𝟙 then B w else 0) = ∑ m, t m := by
    have := sum_cpl (fun j => pM p (!a) j) (fun m j => s m j / pM p (!a) j)
      (fun _ => True) id 𝟙
    simp only [true_and, if_true, id] at this
    rw [hB_def, this]
    refine sum_congr rfl fun m _ => ?_
    rw [bern_true, mul_div_of_le (hs m m).1 (hs m m).2]
    simp [hs_def]
  set Q := blockLaw (emb1 a) A B with hQ_def
  have hor : ∀ a' : Bool, a' = a ∨ a' = !a := fun a' => by cases a' <;> cases a <;> simp
  refine ⟨Q, ⟨⟨blockLaw_nonneg hA0 hB0, by rw [sum_blockLaw, hA1, hB1, mul_one], ?_⟩, ?_⟩, ?_⟩
  · -- consistency, both arms
    intro a' m y
    rw [obs_eq_prob]
    rcases hor a' with rfl | rfl
    · rw [prob_blockLaw _ (fun u => u.1 = m) (fun w => w.2 m = y) (by intro u w; simp [emb1]),
        hAM, hBY]
      have hm := (hθ m).2.2
      cases y
      · simp only [bern_false]
        have : pM p a' m = p a' m 𝟘 + p a' m 𝟙 := by simp [pM]; ring
        rw [mul_sub, mul_one, hm]; linarith
      · simpa using hm
    · rw [prob_blockLaw _ (fun u => u.2 m = y) (fun w => w.1 = m)
        (by intro u w; cases a <;> simp [emb1, and_comm]), hAY, hBM]
      have hm := mul_div_of_le (hp.nonneg (!a) m 𝟙) (cell_le_pM hp (!a) m 𝟙)
      cases y
      · simp only [bern_false]
        have : pM p (!a) m = p (!a) m 𝟘 + p (!a) m 𝟙 := by simp [pM]; ring
        rw [sub_mul, one_mul, mul_comm, hm]; linarith
      · simp only [bern_true]; rw [mul_comm, hm]
  · -- single-world independence
    intro a' m m' y
    rcases hor a' with rfl | rfl
    · rw [prob_blockLaw _ (fun u => u.1 = m') (fun w => w.2 m = y) (by intro u w; simp [emb1]),
        prob_blockLaw _ (fun u => u.1 = m') (fun _ => True) (by intro u w; simp [emb1]),
        prob_blockLaw _ (fun _ => True) (fun w => w.2 m = y) (by intro u w; simp [emb1])]
      simp only [if_true, hA1, hB1]; ring
    · rw [prob_blockLaw _ (fun u => u.2 m = y) (fun w => w.1 = m')
          (by intro u w; cases a <;> simp [emb1, and_comm]),
        prob_blockLaw _ (fun _ => True) (fun w => w.1 = m')
          (by intro u w; cases a <;> simp [emb1]),
        prob_blockLaw _ (fun u => u.2 m = y) (fun _ => True)
          (by intro u w; cases a <;> simp [emb1])]
      simp only [if_true, hA1, hB1]; ring
  · -- the cross-world term
    rw [cw_eq_prob, prob_blockLaw _ (fun _ => True) (fun w => w.2 w.1 = 𝟙)
      (by intro u w; cases a <;> simp [emb1]), hBc]
    simp [hA1]

lemma cLo_spec (hp : IsObs p) (a m : Bool) :
    0 ≤ cLo p a m ∧ cLo p a m ≤ 1 ∧ pM p a m * cLo p a m = p a m 𝟙 :=
  ⟨(div_mem_unit (hp.nonneg _ _ _) (cell_le_pM hp _ _ _)).1,
    (div_mem_unit (hp.nonneg _ _ _) (cell_le_pM hp _ _ _)).2,
    mul_div_of_le (hp.nonneg _ _ _) (cell_le_pM hp _ _ _)⟩

lemma cHi_spec (hp : IsObs p) (a m : Bool) :
    0 ≤ cHi p a m ∧ cHi p a m ≤ 1 ∧ pM p a m * cHi p a m = p a m 𝟙 := by
  by_cases h : pM p a m = 0
  · have := cell_le_pM hp a m 𝟙
    have := hp.nonneg a m 𝟙
    simp only [cHi, h, if_true, zero_mul]; refine ⟨by norm_num, le_refl _, by linarith⟩
  · simp only [cHi, h, if_false]; exact cLo_spec hp a m

lemma rr_attain_min (hp : IsObs p) (a : Bool) : ∃ q ∈ FswiI p, cw a (!a) q = rrMin p a := by
  refine exists_swi hp a (cLo p a) _ (cLo_spec hp a) fun m => ⟨le_refl _, le_min ?_ ?_⟩
  · have := (cLo_spec hp a m).2.1; have := pM_nonneg hp (!a) m
    exact max_le this (by linarith)
  · have := (cLo_spec hp a m).1; have := pM_le_one hp (!a) m
    exact max_le (by linarith) (by linarith)

lemma rr_attain_max (hp : IsObs p) (a : Bool) : ∃ q ∈ FswiI p, cw a (!a) q = rrMax p a := by
  refine exists_swi hp a (cHi p a) _ (cHi_spec hp a) fun m => ⟨?_, le_refl _⟩
  have h1 := cHi_spec hp a m; have h2 := pM_nonneg hp (!a) m; have h3 := pM_le_one hp (!a) m
  exact max_le (le_min h2 h1.1) (le_min (by linarith) (by linarith))

/-! ## Result 1 -/

/-- **Result 1, lower bound**, fully-joint tier: under consistency and `eq:SWI`,
the sharp lower bound on `NDE(a*)` is the Robins–Richardson lower bound. -/
theorem res1_isLeast (hp : IsObs p) (astar : Bool) :
    IsLeast {t | ∃ q ∈ FswiI p, nde astar q = t} (rrLB p astar) := by
  refine ⟨?_, ?_⟩
  · cases astar
    · obtain ⟨q, hq, hv⟩ := rr_attain_min hp 𝟙
      refine ⟨q, hq, ?_⟩
      rw [nde_eq_cw_sub, cw_self hq.1, rrLB]; simpa using hv
    · obtain ⟨q, hq, hv⟩ := rr_attain_max hp 𝟘
      refine ⟨q, hq, ?_⟩
      rw [nde_eq_cw_sub, cw_self hq.1, rrLB]; simp only [Bool.not_false] at hv; rw [hv]
  · rintro t ⟨q, hq, rfl⟩
    rw [nde_eq_cw_sub]
    cases astar
    · have h := (cw_swi_mem hq 𝟙).1
      simp only [Bool.not_true] at h
      rw [cw_self hq.1 𝟘, rrLB]; linarith
    · have h := (cw_swi_mem hq 𝟘).2
      simp only [Bool.not_false] at h
      rw [cw_self hq.1 𝟙, rrLB]; linarith

/-- **Result 1, upper bound**, fully-joint tier. -/
theorem res1_isGreatest (hp : IsObs p) (astar : Bool) :
    IsGreatest {t | ∃ q ∈ FswiI p, nde astar q = t} (rrUB p astar) := by
  refine ⟨?_, ?_⟩
  · cases astar
    · obtain ⟨q, hq, hv⟩ := rr_attain_max hp 𝟙
      refine ⟨q, hq, ?_⟩
      rw [nde_eq_cw_sub, cw_self hq.1, rrUB]; simpa using hv
    · obtain ⟨q, hq, hv⟩ := rr_attain_min hp 𝟘
      refine ⟨q, hq, ?_⟩
      rw [nde_eq_cw_sub, cw_self hq.1, rrUB]; simp only [Bool.not_false] at hv; rw [hv]
  · rintro t ⟨q, hq, rfl⟩
    rw [nde_eq_cw_sub]
    cases astar
    · have h := (cw_swi_mem hq 𝟙).2
      simp only [Bool.not_true] at h
      rw [cw_self hq.1 𝟘, rrUB]; linarith
    · have h := (cw_swi_mem hq 𝟘).1
      simp only [Bool.not_false] at h
      rw [cw_self hq.1 𝟙, rrUB]; linarith

/-! ## The weaker randomization tiers

`eq:SWI` is a statement about the population law, so it is imposed on the
`π`-mixture of the arms. -/

/-- Total randomization `totR1`, consistency and `eq:SWI`. -/
def FtotSWI (p : Bool → Bool → Bool → ℝ) (lam : ℝ) : Set ((RT → ℝ) × (RT → ℝ)) :=
  {qq | qq ∈ Ftot p ∧ SWI (mix lam qq)}

/-- Partial-joint randomization `eq:Rsw`, consistency and `eq:SWI`. -/
def FswSWI (p : Bool → Bool → Bool → ℝ) (lam : ℝ) : Set ((RT → ℝ) × (RT → ℝ)) :=
  {qq | qq ∈ Fsw p ∧ SWI (mix lam qq)}

lemma diag_mem_Fsw {q : RT → ℝ} (hq : q ∈ Fjoint p) : (q, q) ∈ Fsw p :=
  ⟨Fj_nonneg hq, Fj_nonneg hq, Fj_sum_one hq, Fj_sum_one hq,
    fun m y => Fj_obs hq 𝟘 m y, fun m y => Fj_obs hq 𝟙 m y, fun _ _ _ _ => rfl⟩

theorem mix_image_FswSWI {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mix lam '' FswSWI p lam = FswiI p := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨qq, ⟨h, hs⟩, rfl⟩
    exact ⟨(mix_image_Fsw hlam).subset ⟨qq, h, rfl⟩, hs⟩
  · intro q ⟨hq, hs⟩
    have hd : mix lam (q, q) = q := mixOf_diag lam q
    exact ⟨(q, q), ⟨diag_mem_Fsw hq, by rw [hd]; exact hs⟩, hd⟩

theorem mix_image_FtotSWI {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    mix lam '' FtotSWI p lam = FswiI p := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨qq, ⟨h, hs⟩, rfl⟩
    exact ⟨(mix_image_Ftot hlam).subset ⟨qq, h, rfl⟩, hs⟩
  · intro q ⟨hq, hs⟩
    have hd : mix lam (q, q) = q := mixOf_diag lam q
    exact ⟨(q, q), ⟨Fsw_subset_Ftot (diag_mem_Fsw hq), by rw [hd]; exact hs⟩, hd⟩

theorem totSWI_values_eq (g : (RT → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ FtotSWI p lam, g (mix lam qq) = t} = {t | ∃ q ∈ FswiI p, g q = t} :=
  values_eq_of_mixOf_image (mix_image_FtotSWI hlam) g

theorem swSWI_values_eq (g : (RT → ℝ) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    {t | ∃ qq ∈ FswSWI p lam, g (mix lam qq) = t} = {t | ∃ q ∈ FswiI p, g q = t} :=
  values_eq_of_mixOf_image (mix_image_FswSWI hlam) g

/-- **Result 1 under total randomization, lower bound.** -/
theorem res1_tot_isLeast (hp : IsObs p) (astar : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ FtotSWI p lam, nde astar (mix lam qq) = t} (rrLB p astar) := by
  rw [totSWI_values_eq (nde astar) hlam]; exact res1_isLeast hp astar

/-- **Result 1 under total randomization, upper bound.** -/
theorem res1_tot_isGreatest (hp : IsObs p) (astar : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ FtotSWI p lam, nde astar (mix lam qq) = t} (rrUB p astar) := by
  rw [totSWI_values_eq (nde astar) hlam]; exact res1_isGreatest hp astar

/-- **Result 1 under partial-joint randomization, lower bound.** -/
theorem res1_sw_isLeast (hp : IsObs p) (astar : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t | ∃ qq ∈ FswSWI p lam, nde astar (mix lam qq) = t} (rrLB p astar) := by
  rw [swSWI_values_eq (nde astar) hlam]; exact res1_isLeast hp astar

/-- **Result 1 under partial-joint randomization, upper bound.** -/
theorem res1_sw_isGreatest (hp : IsObs p) (astar : Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {t | ∃ qq ∈ FswSWI p lam, nde astar (mix lam qq) = t} (rrUB p astar) := by
  rw [swSWI_values_eq (nde astar) hlam]; exact res1_isGreatest hp astar

end SeparableBounds
