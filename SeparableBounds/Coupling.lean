import SeparableBounds.Basic

/-!
# A transportation lemma with forbidden cells

The attainment half of the Setting II bounds needs a coupling of two laws in
which as little mass as possible lands on "forbidden" pairs.  Rows `r : α` carry
mass `k r` and a label `ℓ r : ι`; columns `j : β` carry mass `c j` and an optional
label `ℓ' j`; a pair is forbidden when the two labels agree.  Writing `K_x` and
`C_x` for the row and column mass with label `x`, and `T` for the total, no
coupling can put less than `K_x + C_x - T` on the forbidden pairs of label `x`.
`exists_plan` says that the largest of these Fréchet limits is attained.

The proof is a greedy argument over columns (`exists_zero_plan`): when every
`K_x + C_x ≤ T`, fill one column at a time from rows of other labels, taking from
each label at least what keeps the condition true for what is left.  That this is
always possible is the deficiency form of Hall's condition: only singleton
label sets can be deficient.  A single label with `K_x + C_x > T` is first paired
off against itself (`exists_plan`).
-/

namespace SeparableBounds

open Finset

section Coupling

variable {α β ι : Type*} [Fintype α] [Fintype β] [DecidableEq ι]
  (ℓ : α → ι) (ℓ' : β → Option ι)

/-- Row mass with label `x`. -/
def labK (k : α → ℝ) (x : ι) : ℝ := ∑ r, if ℓ r = x then k r else 0

/-- Column mass with label `x`. -/
def labC (c : β → ℝ) (x : ι) : ℝ := ∑ j, if ℓ' j = some x then c j else 0

/-- Mass of a plan on the forbidden pairs. -/
def forb (π : α → β → ℝ) : ℝ := ∑ r, ∑ j, if ℓ' j = some (ℓ r) then π r j else 0

variable {ℓ ℓ'}

lemma labK_sum_over (k : α → ℝ) (P : Finset ι) :
    ∑ x ∈ P, labK ℓ k x = ∑ r, if ℓ r ∈ P then k r else 0 := by
  simp only [labK]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_ite_eq P (ℓ r) _

lemma labK_total [Fintype ι] (k : α → ℝ) : ∑ x, labK ℓ k x = ∑ r, k r := by
  rw [labK_sum_over]; simp

lemma labK_nonneg {k : α → ℝ} (hk : ∀ r, 0 ≤ k r) (x : ι) : 0 ≤ labK ℓ k x :=
  sum_nonneg fun r _ => by split_ifs <;> simp [hk r]

lemma labK_sub_le {k : α → ℝ} (hk : ∀ r, 0 ≤ k r) (P : Finset ι) :
    ∑ x ∈ P, labK ℓ k x ≤ ∑ r, k r := by
  rw [labK_sum_over]
  exact sum_le_sum fun r _ => by split_ifs <;> simp [hk r]

/-- The column labels of `P`, plus one column outside them, carry at most the
total mass. -/
lemma labC_sub_add_le [DecidableEq β] {c : β → ℝ} (hc : ∀ j, 0 ≤ c j) (P : Finset ι) (y : β)
    (hy : ∀ x ∈ P, ℓ' y ≠ some x) : ∑ x ∈ P, labC ℓ' c x + c y ≤ ∑ j, c j := by
  have hcy : c y = ∑ j, if j = y then c j else 0 := by simp
  simp only [labC]
  rw [sum_comm, hcy, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = y
  · subst hj
    rw [sum_eq_zero fun x hx => if_neg (hy x hx)]
    simp
  · rw [if_neg hj, add_zero]
    rcases h : ℓ' j with _ | x0
    · simp [hc j]
    · simp only [Option.some.injEq]
      rw [sum_ite_eq]
      split_ifs <;> simp [hc j]

lemma labC_sub_le {c : β → ℝ} (hc : ∀ j, 0 ≤ c j) (P : Finset ι) :
    ∑ x ∈ P, labC ℓ' c x ≤ ∑ j, c j := by
  simp only [labC]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rcases h : ℓ' j with _ | x0
  · simp [hc j]
  · simp only [Option.some.injEq]
    rw [sum_ite_eq]
    split_ifs <;> simp [hc j]

lemma labK_mul (φ : ι → ℝ) (k : α → ℝ) (x : ι) :
    labK ℓ (fun r => φ (ℓ r) * k r) x = φ x * labK ℓ k x := by
  simp only [labK, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs with h
  · rw [h]
  · simp

lemma labC_mul (ψ : Option ι → ℝ) (c : β → ℝ) (x : ι) :
    labC ℓ' (fun j => ψ (ℓ' j) * c j) x = ψ (some x) * labC ℓ' c x := by
  simp only [labC, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h]
  · simp

lemma labK_sub (k g : α → ℝ) (x : ι) :
    labK ℓ (fun r => k r - g r) x = labK ℓ k x - labK ℓ g x := by
  simp only [labK, ← sum_sub_distrib]
  exact sum_congr rfl fun r _ => by split_ifs <;> simp

lemma labC_sub (c h : β → ℝ) (x : ι) :
    labC ℓ' (fun j => c j - h j) x = labC ℓ' c x - labC ℓ' h x := by
  simp only [labC, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- **No forbidden mass at all**, when no label is over-full. -/
theorem exists_zero_plan [Fintype ι] [DecidableEq β] : ∀ (s : Finset β) (k : α → ℝ) (c : β → ℝ),
    (∀ r, 0 ≤ k r) → (∀ j, 0 ≤ c j) → (∀ j ∉ s, c j = 0) → ∑ r, k r = ∑ j, c j →
    (∀ x, labK ℓ k x + labC ℓ' c x ≤ ∑ r, k r) →
    ∃ π : α → β → ℝ, (∀ r j, 0 ≤ π r j) ∧ (∀ r, ∑ j, π r j = k r) ∧
      (∀ j, ∑ r, π r j = c j) ∧ (∀ r j, ℓ' j = some (ℓ r) → π r j = 0) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k c hk hc hs hsum _
    have hc0 : ∀ j, c j = 0 := fun j => hs j (by simp)
    have hk0 : ∀ r, k r = 0 := by
      have h : ∑ r, k r = 0 := by rw [hsum]; simp [hc0]
      exact fun r => (sum_eq_zero_iff_of_nonneg (fun r _ => hk r)).1 h r (mem_univ r)
    exact ⟨fun _ _ => 0, fun _ _ => le_refl 0, fun r => by simp [hk0],
      fun j => by simp [hc0], fun _ _ _ => rfl⟩
  | @insert y s hy ih =>
    intro k c hk hc hs hsum hlab
    set T := ∑ r, k r with hT
    have hcyT : c y ≤ T := hsum ▸ single_le_sum (fun j _ => hc j) (mem_univ y)
    -- label-level targets for the draws on column `y`
    set lo : ι → ℝ := fun x =>
      if ℓ' y = some x then 0 else max 0 (labK ℓ k x + labC ℓ' c x + c y - T) with hlo_def
    set hi : ι → ℝ := fun x => if ℓ' y = some x then 0 else labK ℓ k x with hhi_def
    have hlo0 : ∀ x, 0 ≤ lo x := fun x => by
      simp only [hlo_def]; split_ifs <;> simp
    have hlohi : ∀ x, lo x ≤ hi x := fun x => by
      simp only [hlo_def, hhi_def]
      split_ifs with h
      · exact le_refl 0
      · have h1 := labC_sub_add_le (ℓ' := ℓ') hc {x} y (by simpa using h)
        rw [sum_singleton, ← hsum] at h1
        exact max_le (labK_nonneg (ℓ := ℓ) hk x) (by linarith)
    have hSlo : ∑ x, lo x ≤ c y := by
      set P := univ.filter fun x => ℓ' y ≠ some x ∧ 0 < labK ℓ k x + labC ℓ' c x + c y - T
      have he : ∑ x, lo x = ∑ x ∈ P, (labK ℓ k x + labC ℓ' c x + c y - T) := by
        rw [sum_filter]
        refine sum_congr rfl fun x _ => ?_
        simp only [hlo_def]
        by_cases h : ℓ' y = some x
        · simp [h]
        · by_cases hd : 0 < labK ℓ k x + labC ℓ' c x + c y - T
          · simp [h, hd, le_of_lt hd]
          · simp [h, hd, not_lt.1 hd]
      rw [he]
      rcases Nat.lt_or_ge P.card 2 with hcard | hcard
      · by_cases hP : P = ∅
        · simp [hP, hc y]
        · obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.2 hP
          have hP1 : P = {x0} := eq_singleton_iff_unique_mem.2
            ⟨hx0, fun x hx => card_le_one.1 (by omega) x hx x0 hx0⟩
          rw [hP1, sum_singleton]
          linarith [hlab x0]
      · have e : ∑ x ∈ P, (labK ℓ k x + labC ℓ' c x + c y - T)
            = ∑ x ∈ P, labK ℓ k x + ∑ x ∈ P, labC ℓ' c x + (P.card : ℝ) * (c y - T) := by
          rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
            nsmul_eq_mul, nsmul_eq_mul]
          ring
        have h1 := labK_sub_le (ℓ := ℓ) hk P
        have h2 := labC_sub_add_le (ℓ' := ℓ') hc P y fun x hx => (mem_filter.1 hx).2.1
        have h3 : (P.card : ℝ) * (c y - T) ≤ 2 * (c y - T) :=
          mul_le_mul_of_nonpos_right (by exact_mod_cast hcard) (by linarith)
        rw [e]
        linarith
    have hShi : c y ≤ ∑ x, hi x := by
      rcases hy' : ℓ' y with _ | x0
      · simp only [hhi_def, hy', reduceCtorEq, if_false]
        rw [labK_total (ℓ := ℓ)]; linarith
      · have hge : c y ≤ labC ℓ' c x0 := by
          have := single_le_sum (f := fun j => if ℓ' j = some x0 then c j else 0)
            (fun j _ => by split_ifs <;> simp [hc j]) (mem_univ y)
          simpa [hy', labC] using this
        have hsplit : ∑ x, hi x = ∑ x, labK ℓ k x - labK ℓ k x0 := by
          have : ∀ x, hi x = labK ℓ k x - (if x0 = x then labK ℓ k x else 0) := by
            intro x; by_cases h : x0 = x <;> simp [hhi_def, hy', h]
          rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, sum_ite_eq]
          simp
        rw [hsplit, labK_total (ℓ := ℓ)]
        linarith [hlab x0]
    -- interpolate
    set t := (c y - ∑ x, lo x) / (∑ x, hi x - ∑ x, lo x) with ht_def
    set F : ι → ℝ := fun x => lo x + t * (hi x - lo x) with hF_def
    have hden : 0 ≤ ∑ x, hi x - ∑ x, lo x := by
      linarith [sum_le_sum fun x (_ : x ∈ univ) => hlohi x]
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) hden
    have hSF : ∑ x, F x = c y := by
      simp only [hF_def]
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      by_cases h0 : ∑ x, hi x - ∑ x, lo x = 0
      · rw [h0, mul_zero, add_zero]; linarith
      · rw [ht_def, div_mul_cancel₀ _ h0]; ring
    have hFlo : ∀ x, lo x ≤ F x := fun x =>
      le_add_of_nonneg_right (mul_nonneg ht0 (sub_nonneg.2 (hlohi x)))
    have hFhi : ∀ x, F x ≤ hi x := fun x => by
      have := mul_le_of_le_one_left (sub_nonneg.2 (hlohi x)) ht1
      simp only [hF_def]; linarith
    have hF0 : ∀ x, 0 ≤ F x := fun x => (hlo0 x).trans (hFlo x)
    have hFle : ∀ x, F x ≤ labK ℓ k x := fun x => (hFhi x).trans (by
      simp only [hhi_def]; split_ifs
      · exact labK_nonneg (ℓ := ℓ) hk x
      · exact le_refl _)
    have hFforb : ∀ x, ℓ' y = some x → F x = 0 := fun x h => by simp [hF_def, hlo_def, hhi_def, h]
    -- row-level draws
    set φ : ι → ℝ := fun x => F x / labK ℓ k x with hφ_def
    set f : α → ℝ := fun r => φ (ℓ r) * k r with hf_def
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => div_nonneg (hF0 x) (labK_nonneg (ℓ := ℓ) hk x)
    have hφ1 : ∀ x, φ x ≤ 1 := fun x => div_le_one_of_le₀ (hFle x) (labK_nonneg (ℓ := ℓ) hk x)
    have hlabf : ∀ x, labK ℓ f x = F x := by
      intro x
      rw [hf_def, labK_mul]
      by_cases h0 : labK ℓ k x = 0
      · have := hFle x
        rw [h0] at this
        rw [h0, mul_zero]; linarith [hF0 x]
      · exact div_mul_cancel₀ _ h0
    have hf0 : ∀ r, 0 ≤ f r := fun r => mul_nonneg (hφ0 _) (hk r)
    have hfk : ∀ r, f r ≤ k r := fun r => mul_le_of_le_one_left (hk r) (hφ1 _)
    have hfforb : ∀ r, ℓ' y = some (ℓ r) → f r = 0 := fun r h => by
      simp [hf_def, hφ_def, hFforb _ h]
    have hfsum : ∑ r, f r = c y := by
      rw [← labK_total (ℓ := ℓ) f]; simp only [hlabf]; exact hSF
    -- the remaining problem
    set k' : α → ℝ := fun r => k r - f r with hk'_def
    set c' : β → ℝ := fun j => if j = y then 0 else c j with hc'_def
    have hk' : ∀ r, 0 ≤ k' r := fun r => sub_nonneg.2 (hfk r)
    have hc' : ∀ j, 0 ≤ c' j := fun j => by by_cases hj : j = y <;> simp [hc'_def, hj, hc j]
    have hs' : ∀ j ∉ s, c' j = 0 := fun j hj => by
      by_cases hjy : j = y
      · simp [hc'_def, hjy]
      · simp only [hc'_def, if_neg hjy]; exact hs j (by simp [hjy, hj])
    have hTk' : ∑ r, k' r = T - c y := by
      simp only [hk'_def]; rw [sum_sub_distrib, hfsum]
    have hTc' : ∑ j, c' j = ∑ j, c j - c y := by
      have : ∑ j, c j = ∑ j, (c' j + if j = y then c j else 0) :=
        sum_congr rfl fun j _ => by by_cases hj : j = y <;> simp [hc'_def, hj]
      rw [this, sum_add_distrib]; simp
    have hsum' : ∑ r, k' r = ∑ j, c' j := by rw [hTk', hTc', ← hsum]
    have hlab' : ∀ x, labK ℓ k' x + labC ℓ' c' x ≤ ∑ r, k' r := by
      intro x
      have hk'x : labK ℓ k' x = labK ℓ k x - F x := by
        rw [← hlabf x, hk'_def, labK_sub]
      have hc'x : labC ℓ' c' x = labC ℓ' c x - (if ℓ' y = some x then c y else 0) := by
        have e : (if ℓ' y = some x then c y else 0)
            = ∑ j, if j = y then (if ℓ' j = some x then c j else 0) else 0 := by simp
        simp only [labC, hc'_def]
        rw [e, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by by_cases hj : j = y <;> simp [hj]
      rw [hk'x, hc'x, hTk']
      by_cases h : ℓ' y = some x
      · rw [if_pos h, hFforb x h]; linarith [hlab x]
      · rw [if_neg h]
        have h1 := hFlo x
        simp only [hlo_def, if_neg h] at h1
        linarith [le_max_right 0 (labK ℓ k x + labC ℓ' c x + c y - T)]
    obtain ⟨π', hπ0, hrow, hcol, hzero⟩ := ih k' c' hk' hc' hs' hsum' hlab'
    refine ⟨fun r j => π' r j + (if j = y then f r else 0), fun r j => ?_, fun r => ?_,
      fun j => ?_, fun r j h => ?_⟩
    · show 0 ≤ π' r j + (if j = y then f r else 0)
      have := hπ0 r j
      split_ifs
      · linarith [hf0 r]
      · linarith
    · rw [sum_add_distrib, hrow]; simp [hk'_def]
    · rw [sum_add_distrib, hcol]
      by_cases hj : j = y
      · subst hj; simp [hc'_def, hfsum]
      · simp [hc'_def, hj]
    · by_cases hj : j = y
      · subst hj; simp [hzero r _ h, hfforb r h]
      · simp [hzero r j h, hj]

/-- **The transportation lemma.**  If every label's Fréchet limit
`K_x + C_x - T` is at most `D ≥ 0`, some coupling puts at most `D` on the
forbidden pairs. -/
theorem exists_plan [Fintype ι] [DecidableEq β] (k : α → ℝ) (c : β → ℝ) (hk : ∀ r, 0 ≤ k r) (hc : ∀ j, 0 ≤ c j)
    (hsum : ∑ r, k r = ∑ j, c j) {D : ℝ} (hD : 0 ≤ D)
    (hlab : ∀ x, labK ℓ k x + labC ℓ' c x - ∑ r, k r ≤ D) :
    ∃ π : α → β → ℝ, (∀ r j, 0 ≤ π r j) ∧ (∀ r, ∑ j, π r j = k r) ∧
      (∀ j, ∑ r, π r j = c j) ∧ forb ℓ ℓ' π ≤ D := by
  by_cases h : ∀ x, labK ℓ k x + labC ℓ' c x ≤ ∑ r, k r
  · obtain ⟨π, h0, hr, hc', hz⟩ := exists_zero_plan univ k c hk hc (by simp) hsum h
    refine ⟨π, h0, hr, hc', ?_⟩
    have : forb ℓ ℓ' π = 0 := sum_eq_zero fun r _ => sum_eq_zero fun j _ => by
      split_ifs with hj
      · exact hz r j hj
      · rfl
    linarith
  push Not at h
  obtain ⟨xs, hxs⟩ := h
  set T := ∑ r, k r with hT
  set K := labK ℓ k xs with hK_def
  set C := labC ℓ' c xs with hC_def
  set E := K + C - T with hE_def
  have hE : 0 < E := by linarith
  have hED : E ≤ D := hlab xs
  have hKT : K ≤ T := by simpa using labK_sub_le (ℓ := ℓ) hk {xs}
  have hCT : C ≤ T := by rw [hsum]; simpa using labC_sub_le (ℓ' := ℓ') hc {xs}
  have hKpos : 0 < K := by linarith
  have hCpos : 0 < C := by linarith
  -- pair `E` of label-`xs` rows with `E` of label-`xs` columns
  set φ : ι → ℝ := fun x => if x = xs then E / K else 0 with hφ_def
  set ψ : Option ι → ℝ := fun o => if o = some xs then E / C else 0 with hψ_def
  set g : α → ℝ := fun r => φ (ℓ r) * k r with hg_def
  set h : β → ℝ := fun j => ψ (ℓ' j) * c j with hh_def
  have hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => by
    simp only [hφ_def]; split_ifs
    · exact ⟨div_nonneg hE.le hKpos.le, div_le_one_of_le₀ (by linarith) hKpos.le⟩
    · simp
  have hψ01 : ∀ o, 0 ≤ ψ o ∧ ψ o ≤ 1 := fun o => by
    simp only [hψ_def]; split_ifs
    · exact ⟨div_nonneg hE.le hCpos.le, div_le_one_of_le₀ (by linarith) hCpos.le⟩
    · simp
  have hg0 : ∀ r, 0 ≤ g r := fun r => mul_nonneg (hφ01 _).1 (hk r)
  have hgk : ∀ r, g r ≤ k r := fun r => mul_le_of_le_one_left (hk r) (hφ01 _).2
  have hh0 : ∀ j, 0 ≤ h j := fun j => mul_nonneg (hψ01 _).1 (hc j)
  have hhc : ∀ j, h j ≤ c j := fun j => mul_le_of_le_one_left (hc j) (hψ01 _).2
  have hlabg : ∀ x, labK ℓ g x = if x = xs then E else 0 := fun x => by
    rw [hg_def, labK_mul]
    by_cases hx : x = xs
    · subst hx; simp only [hφ_def, if_true]; exact div_mul_cancel₀ _ hKpos.ne'
    · simp [hφ_def, hx]
  have hlabh : ∀ x, labC ℓ' h x = if x = xs then E else 0 := fun x => by
    rw [hh_def, labC_mul]
    by_cases hx : x = xs
    · subst hx; simp only [hψ_def, if_true]; exact div_mul_cancel₀ _ hCpos.ne'
    · simp [hψ_def, hx]
  have hgsum : ∑ r, g r = E := by rw [← labK_total (ℓ := ℓ) g]; simp [hlabg]
  have hhsum : ∑ j, h j = E := by
    have : ∑ j, h j = labC ℓ' h xs := sum_congr rfl fun j _ => by
      by_cases hj : ℓ' j = some xs
      · simp [hj]
      · simp [hj, hh_def, hψ_def]
    rw [this, hlabh, if_pos rfl]
  -- the rest has no over-full label
  set k₁ : α → ℝ := fun r => k r - g r with hk₁_def
  set c₁ : β → ℝ := fun j => c j - h j with hc₁_def
  have hT₁ : ∑ r, k₁ r = T - E := by simp only [hk₁_def]; rw [sum_sub_distrib, hgsum]
  have hsum₁ : ∑ r, k₁ r = ∑ j, c₁ j := by
    rw [hT₁]; simp only [hc₁_def]; rw [sum_sub_distrib, hhsum, ← hsum]
  have hlab₁ : ∀ x, labK ℓ k₁ x + labC ℓ' c₁ x ≤ ∑ r, k₁ r := by
    intro x
    rw [hk₁_def, hc₁_def, labK_sub, labC_sub, hlabg, hlabh, hT₁]
    by_cases hx : x = xs
    · subst hx; simp only [if_true]; linarith
    · simp only [hx, if_false, sub_zero]
      have h1 := labK_sub_le (ℓ := ℓ) hk {x, xs}
      have h2 := labC_sub_le (ℓ' := ℓ') hc {x, xs}
      rw [sum_pair hx] at h1 h2
      rw [← hsum] at h2
      linarith
  obtain ⟨π₀, h0, hr, hcl, hz⟩ := exists_zero_plan univ k₁ c₁
    (fun r => sub_nonneg.2 (hgk r)) (fun j => sub_nonneg.2 (hhc j)) (by simp) hsum₁ hlab₁
  refine ⟨fun r j => π₀ r j + g r * h j / E, fun r j => ?_, fun r => ?_, fun j => ?_, ?_⟩
  · exact add_nonneg (h0 r j) (div_nonneg (mul_nonneg (hg0 r) (hh0 j)) hE.le)
  · rw [sum_add_distrib, hr, ← sum_div, ← mul_sum, hhsum, mul_div_cancel_right₀ _ hE.ne']
    simp [hk₁_def]
  · rw [sum_add_distrib, hcl]
    simp only [mul_div_assoc]
    rw [← sum_mul]
    simp only [div_eq_mul_inv, hgsum]
    rw [mul_comm (h j) E⁻¹, ← mul_assoc, mul_inv_cancel₀ hE.ne', one_mul]
    simp [hc₁_def]
  · have hsplit : forb ℓ ℓ' (fun r j => π₀ r j + g r * h j / E)
        = forb ℓ ℓ' π₀ + forb ℓ ℓ' (fun r j => g r * h j / E) := by
      simp only [forb, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => by split_ifs <;> simp
    have hz0 : forb ℓ ℓ' π₀ = 0 := sum_eq_zero fun r _ => sum_eq_zero fun j _ => by
      split_ifs with hj
      · exact hz r j hj
      · rfl
    have hpre : forb ℓ ℓ' (fun r j => g r * h j / E) ≤ E := by
      have : ∑ r, ∑ j, g r * h j / E = E := by
        simp only [← sum_div, ← mul_sum, hhsum, ← sum_mul, hgsum]
        exact mul_div_cancel_right₀ _ hE.ne'
      calc forb ℓ ℓ' (fun r j => g r * h j / E) ≤ ∑ r, ∑ j, g r * h j / E :=
            sum_le_sum fun r _ => sum_le_sum fun j _ => by
              split_ifs
              · exact le_refl _
              · exact div_nonneg (mul_nonneg (hg0 r) (hh0 j)) hE.le
        _ = E := this
    rw [hsplit, hz0]; linarith

end Coupling

end SeparableBounds
