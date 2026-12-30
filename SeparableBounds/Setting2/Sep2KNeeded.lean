import SeparableBounds.Setting2.Gabriel

/-!
# Theorem 4 needs `sep2K`

Theorem 4 assumes, besides the marginal exclusions `sep2`, the joint condition
`sep2K` on the pair `K = (L, M(·, L))`.  Section `app:align_II_pop` states that
`sep2` alone does not suffice, and explains why without giving an example.  This
file supplies one.

The observed law `pce` is
`Pr(L = 0, M = 0, Y = 0 ∣ A = 0) = Pr(L = 1, M = 1, Y = 0 ∣ A = 0) = 1/2`,
`Pr(L = 0, M = 0, Y = 1 ∣ A = 1) = 9/10`, `Pr(L = 1, M = 1, Y = 0 ∣ A = 1) = 1/10`.
For it the Gabriel et al. lower limit on `NDE(0, 0, 0)` is `2/5`
(`sdeLB2_pce`, `gabLB2_pce`).

The law `Qce` on expanded response types has three types, of weights 1/2, 2/5
and 1/10.  `L` and `Y` are separable in each.  `M` is separable except in the
world `(A^L, A^M, A^Y) = (0, 0, 1)` at `l = 0`, where its value is swapped.
Because `Pr{M(A^M = 0, l = 0) = 1} = 1/2`, the swap leaves every marginal law
unchanged, so `sep2` holds (`sep2_Qce`).  But `sep2K` fails (`not_sep2K_Qce`): in
that world every subject has `M = 1`, whatever its `L`.  Arm 1 puts no mass on
`M = 1, Y = 1`, so `Y(A^Y = 1, M = 1, l) = 0` is compatible with the data, and
`SDE(0, 0) = 0 < 2/5` (`sde2_Qce`).

`thm4_needs_sep2K` states the failure for the single-law program, and
`thm4_tot_needs_sep2K` and `thm4_sw_needs_sep2K` for both two-arm randomization
tiers, through the pair `(Qce, Qce)`.  Under `sep2` alone the sharp lower bound
for this law is `0` (`sep2_isLeast_pce`).
-/

namespace SeparableBounds
namespace Setting2

open Finset

/-! ## The programs without `sep2K` -/

/-- The single-law program under consistency, determinism and `sep2` alone. -/
def FsepX2 (p : Bool → Bool → Bool → Bool → ℝ) : Set (XRT2 → ℝ) :=
  {Q | Q ∈ FobsX2 p ∧ Sep2 Q}

/-- `FtotPopX2` with `sep2K` dropped. -/
def FtotSepX2 (p : Bool → Bool → Bool → Bool → ℝ) (lam : ℝ) :
    Set ((XRT2 → ℝ) × (XRT2 → ℝ)) :=
  {QQ | (∀ R, 0 ≤ QQ.1 R) ∧ (∀ R, 0 ≤ QQ.2 R) ∧ (∑ R, QQ.1 R = 1) ∧ (∑ R, QQ.2 R = 1) ∧
        (∀ l m y, xobs2 QQ.1 𝟘 l m y = p 𝟘 l m y) ∧
        (∀ l m y, xobs2 QQ.2 𝟙 l m y = p 𝟙 l m y) ∧
        (∀ a l m y, xobs2 QQ.1 a l m y = xobs2 QQ.2 a l m y) ∧
        Sep2 (mixX2 lam QQ)}

/-- `FswPopX2` with `sep2K` dropped. -/
def FswSepX2 (p : Bool → Bool → Bool → Bool → ℝ) (lam : ℝ) :
    Set ((XRT2 → ℝ) × (XRT2 → ℝ)) :=
  {QQ | (∀ R, 0 ≤ QQ.1 R) ∧ (∀ R, 0 ≤ QQ.2 R) ∧ (∑ R, QQ.1 R = 1) ∧ (∑ R, QQ.2 R = 1) ∧
        (∀ l m y, xobs2 QQ.1 𝟘 l m y = p 𝟘 l m y) ∧
        (∀ l m y, xobs2 QQ.2 𝟙 l m y = p 𝟙 l m y) ∧
        (∀ astar lstar mstar l m y,
          xswMass2 QQ.1 astar lstar mstar l m y = xswMass2 QQ.2 astar lstar mstar l m y) ∧
        Sep2 (mixX2 lam QQ)}

lemma FpopX2_subset_FsepX2 {p : Bool → Bool → Bool → Bool → ℝ} : FpopX2 p ⊆ FsepX2 p :=
  fun _ h => ⟨h.1, h.2.1⟩

lemma FswSepX2_subset_FtotSepX2 {p : Bool → Bool → Bool → Bool → ℝ} {lam : ℝ} :
    FswSepX2 p lam ⊆ FtotSepX2 p lam :=
  fun _ ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨h0, h1, h2, h3, h4, h5, fun a l m y => h6 a l m l m y, h7⟩

/-! ## The observed law -/

/-- The observed law of the counterexample. -/
noncomputable def pce (a l m y : Bool) : ℝ :=
  if a then (if !l && !m && y then 9/10 else if l && m && !y then 1/10 else 0)
  else (if !l && !m && !y then 1/2 else if l && m && !y then 1/2 else 0)

lemma pce_isObs : IsObs2 pce := by
  refine ⟨fun a l m y => ?_, fun a => ?_⟩
  · cases a <;> cases l <;> cases m <;> cases y <;> norm_num [pce]
  · cases a <;> norm_num [pce]

/-- The min-overlap lower limit on `NDE(0, 0, 0)` is `2/5`. -/
lemma sdeLB2_pce : sdeLB2 pce 𝟘 = 2/5 := by
  simp [sdeLB2, ovMin2, ovDef2, ovTerm2, pK2, pY2, pce]
  norm_num [max_def]

/-- The printed lower limit `eq:bounds_SDE_II_0` is `2/5`. -/
lemma gabLB2_pce : gabLB2 pce 𝟘 = 2/5 := by
  rw [gabLB2_eq pce_isObs, sdeLB2_pce]

/-! ## The law on expanded response types -/

/-- `L(a_l)` for the three types: `(L(0), L(1)) = (0, 0), (1, 0), (1, 1)`. -/
def Lce : Fin 3 → Bool → Bool
  | 0 => fun _ => 𝟘
  | 1 => fun aL => !aL
  | 2 => fun _ => 𝟙

/-- The three response types.  `M(A^M = 0, l) = L(0)` for every `l`, except in
the world `(A^L, A^M, A^Y) = (0, 0, 1)` at `l = 0`, where it is `1 - L(0)`. -/
def Tce (i : Fin 3) : XRT2 :=
  ⟨fun aL _ _ => Lce i aL,
   fun aM aL aY l => if aM then l else if (!aL && aY && !l) then !Lce i 𝟘 else Lce i 𝟘,
   fun aY _ _ m l => aY && !m && !l⟩

/-- The weights of the three types. -/
noncomputable def wce : Fin 3 → ℝ
  | 0 => 1/2
  | 1 => 2/5
  | 2 => 1/10

/-- The law on `XRT2`: point masses `wce i` at `Tce i`. -/
noncomputable def Qce (R : XRT2) : ℝ := ∑ i, if Tce i = R then wce i else 0

lemma prob_Qce (P : XRT2 → Prop) [DecidablePred P] :
    prob Qce P = ∑ i, if P (Tce i) then wce i else 0 := by
  rw [prob_eq_sum_filter]
  exact (sum_push_mem_gen _ Tce wce).trans (by simp [mem_filter])

lemma Qce_mem : Qce ∈ FobsX2 pce := by
  refine ⟨fun R => sum_nonneg fun i _ => ?_, ?_, fun a l m y => ?_⟩
  · split_ifs
    · fin_cases i <;> norm_num [wce]
    · exact le_refl 0
  · rw [show (∑ R, Qce R) = ∑ R, ∑ i, if Tce i = R then wce i else 0 from rfl, sum_push_total]
    simp [Fin.sum_univ_three, wce]; norm_num
  · rw [xobs2_eq_prob, prob_Qce]
    cases a <;> cases l <;> cases m <;> cases y <;>
      simp [Fin.sum_univ_three, Tce, Lce, wce, pce] <;> norm_num

/-- **`Qce` satisfies `sep2`.** -/
lemma sep2_Qce : Sep2 Qce := by
  refine ⟨fun aL aM aY l => ?_, fun aL aM aY l m => ?_, fun aL aM aY l m y => ?_⟩
  · rw [prob_Qce, prob_Qce]; rfl
  · rw [prob_Qce, prob_Qce]
    cases aL <;> cases aM <;> cases aY <;> cases l <;> cases m <;>
      simp [Fin.sum_univ_three, Tce, Lce, wce] <;> norm_num
  · rw [prob_Qce, prob_Qce]; rfl

/-- **`Qce` violates `sep2K`.** -/
lemma not_sep2K_Qce : ¬ Sep2K Qce := by
  intro h
  have := h 𝟘 𝟘 𝟙 𝟘 𝟘
  rw [prob_Qce, prob_Qce] at this
  simp [Fin.sum_univ_three, Tce, Lce, wce] at this

/-- **`SDE(0, 0) = 0` under `Qce`.** -/
lemma sde2_Qce : sde2 𝟘 𝟘 Qce = 0 := by
  rw [sde2_eq_xcw2, xcw2, xcw2, prob_Qce, prob_Qce]
  simp [Tce, xY]

/-! ## The failure of Theorem 4 without `sep2K` -/

/-- **Theorem 4 fails under `sep2` alone**: the Gabriel et al. lower limit on
`NDE(0, 0, 0)` is not even a valid lower bound on `SDE(0, 0)`. -/
theorem thm4_needs_sep2K :
    gabLB2 pce 𝟘 ∉ lowerBounds {t | ∃ Q ∈ FsepX2 pce, sde2 𝟘 𝟘 Q = t} := by
  intro h
  have := h ⟨Qce, ⟨Qce_mem, sep2_Qce⟩, rfl⟩
  rw [gabLB2_pce, sde2_Qce] at this
  norm_num at this

/-- Under `sep2` alone the sharp lower bound on `SDE(0, 0)` for this law is `0`. -/
theorem sep2_isLeast_pce : IsLeast {t | ∃ Q ∈ FsepX2 pce, sde2 𝟘 𝟘 Q = t} 0 := by
  refine ⟨⟨Qce, ⟨Qce_mem, sep2_Qce⟩, sde2_Qce⟩, ?_⟩
  rintro t ⟨Q, hQ, rfl⟩
  have hY0 : pY2 pce 𝟘 = 0 := by simp [pY2, pce]
  rw [sde2_eq_xcw2, xcw2_diag hQ.1 𝟘, hY0, sub_zero]
  exact prob_nonneg hQ.1.1

/-- The diagonal pair `(Qce, Qce)` lies in the partial-joint program without
`sep2K`, for every allocation ratio. -/
lemma Qce_pair_mem (lam : ℝ) : (Qce, Qce) ∈ FswSepX2 pce lam := by
  have hd : mixX2 lam (Qce, Qce) = Qce := mixOf_diag lam Qce
  exact ⟨Qce_mem.1, Qce_mem.1, Qce_mem.2.1, Qce_mem.2.1, fun l m y => Qce_mem.2.2 𝟘 l m y,
    fun l m y => Qce_mem.2.2 𝟙 l m y, fun _ _ _ _ _ _ => rfl, by rw [hd]; exact sep2_Qce⟩

/-- **Theorem 4 fails under `sep2` and partial-joint randomization without
`sep2K`.** -/
theorem thm4_sw_needs_sep2K (lam : ℝ) :
    gabLB2 pce 𝟘 ∉ lowerBounds {t | ∃ QQ ∈ FswSepX2 pce lam, sde2 𝟘 𝟘 (mixX2 lam QQ) = t} := by
  intro h
  have := h ⟨(Qce, Qce), Qce_pair_mem lam, rfl⟩
  rw [show mixX2 lam (Qce, Qce) = Qce from mixOf_diag lam Qce, gabLB2_pce, sde2_Qce] at this
  norm_num at this

/-- **Theorem 4 fails under `sep2` and total randomization without `sep2K`.** -/
theorem thm4_tot_needs_sep2K (lam : ℝ) :
    gabLB2 pce 𝟘 ∉ lowerBounds {t | ∃ QQ ∈ FtotSepX2 pce lam, sde2 𝟘 𝟘 (mixX2 lam QQ) = t} := by
  intro h
  have := h ⟨(Qce, Qce), FswSepX2_subset_FtotSepX2 (Qce_pair_mem lam), rfl⟩
  rw [show mixX2 lam (Qce, Qce) = Qce from mixOf_diag lam Qce, gabLB2_pce, sde2_Qce] at this
  norm_num at this

end Setting2
end SeparableBounds
