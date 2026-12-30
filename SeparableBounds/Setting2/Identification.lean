import SeparableBounds.Setting2.Result3Sharpness
import SeparableBounds.Setting2.Sep2KNeeded

/-!
# Point identification in Setting II

**`NDE(a, a', a)`** is identified under the extended cross-world independence
`eq:CW2` and consistency (`nde2_identified`), with the functional
`∑_{l,m} {Pr(Y = 1 ∣ A = 1, M = m, L = l) - Pr(Y = 1 ∣ A = 0, M = m, L = l)}
Pr(M = m ∣ A = a', L = l) Pr(L = l ∣ A = a)` (`idNDE2`).  The extended form of
Remark 1, total randomization `totR2`, is `nde2_identified_tot`.

**`SDE(a_m, a_l)`** is identified with the functional of `NDE(a_l, a_m, a_l)`
under determinism, `sep2` and `eq:SW2sep` (`sde2_identified`), for every
`(a_m, a_l)`, and at every randomization tier, Remark 2 included.  As the
manuscript says, `sep2K` is not needed here.  The two lines of `eq:SW2sep` factor
each term into marginals, `sep2` moves them to the diagonal, and `eq:SW2sep` on
the diagonal identifies them.

**`sep2` + `eq:SW2sep` + `eq:CW2` ⟹ `sep2K`** (`sep2K_of_cw2`), the claim after
`sep2K` in the manuscript.  It uses only the second line of each independence
assumption.
-/

namespace SeparableBounds
namespace Setting2

open Finset

variable {p : Bool → Bool → Bool → Bool → ℝ}

/-! ## The independence assumptions -/

/-- **`eq:CW2`**: `Y(a, l, m) ⫫ {M(a', l'), L(a'')}` and `M(a', l') ⫫ L(a'')`. -/
def CW2 (q : RT2 → ℝ) : Prop :=
  (∀ a a' a'' l l' m m' l'' y,
    prob q (fun r => (r.L a'' = l'' ∧ r.M a' l' = m') ∧ r.Y a m l = y)
      = prob q (fun r => r.L a'' = l'' ∧ r.M a' l' = m') * prob q (fun r => r.Y a m l = y)) ∧
  (∀ a' a'' l' m' l'', prob q (fun r => r.L a'' = l'' ∧ r.M a' l' = m')
      = prob q (fun r => r.L a'' = l'') * prob q (fun r => r.M a' l' = m'))

lemma CW2.sw2 {q : RT2 → ℝ} (h : CW2 q) : SW2 q :=
  fun a l m l' m' y => h.1 a a a l l m m' l' y

/-- **`eq:SW2sep`**: in each world `(a^L, a^M, a^Y)`,
`Y(·, l, m) ⫫ {M(·, l), L(·)}` and `M(·, l) ⫫ L(·)`. -/
def SW2sep (Q : XRT2 → ℝ) : Prop :=
  (∀ aL aM aY l m l' m' y,
    prob Q (fun R => (R.L aL aM aY = l' ∧ R.M aM aL aY l = m') ∧ R.Y aY aM aL m l = y)
      = prob Q (fun R => R.L aL aM aY = l' ∧ R.M aM aL aY l = m')
        * prob Q (fun R => R.Y aY aM aL m l = y)) ∧
  (∀ aL aM aY l l' m', prob Q (fun R => R.L aL aM aY = l' ∧ R.M aM aL aY l = m')
      = prob Q (fun R => R.L aL aM aY = l') * prob Q (fun R => R.M aM aL aY l = m'))

/-- The second line of `eq:CW2` for the original counterfactuals, which under
determinism are the diagonal ones: `M(a', l') ⫫ L(a'')`. -/
def CW2ML (Q : XRT2 → ℝ) : Prop :=
  ∀ a' a'' l' m' l'', prob Q (fun R => R.L a'' a'' a'' = l'' ∧ R.M a' a' a' l' = m')
    = prob Q (fun R => R.L a'' a'' a'' = l'') * prob Q (fun R => R.M a' a' a' l' = m')

/-! ## The identifying functional -/

/-- `Pr(Y = 1 ∣ A = a, L = l, M = m)`. -/
noncomputable def condY2 (p : Bool → Bool → Bool → Bool → ℝ) (a l m : Bool) : ℝ :=
  p a l m 𝟙 / pK2 p a l m

/-- `Pr(M = m ∣ A = a, L = l)`. -/
noncomputable def condM2 (p : Bool → Bool → Bool → Bool → ℝ) (a l m : Bool) : ℝ :=
  pK2 p a l m / pL p a l

/-- `∑_{l,m} Pr(Y = 1 ∣ A = a_y, L = l, M = m) Pr(M = m ∣ A = a', L = l) Pr(L = l ∣ A = a)`. -/
noncomputable def idT2 (p : Bool → Bool → Bool → Bool → ℝ) (aY a' a : Bool) : ℝ :=
  ∑ l, ∑ m, condY2 p aY l m * condM2 p a' l m * pL p a l

/-- The identifying functional of `NDE(a, a', a)` and `SDE(a', a)`. -/
noncomputable def idNDE2 (p : Bool → Bool → Bool → Bool → ℝ) (a a' : Bool) : ℝ :=
  ∑ l, ∑ m, (condY2 p 𝟙 l m - condY2 p 𝟘 l m) * condM2 p a' l m * pL p a l

lemma idNDE2_eq (a a' : Bool) : idNDE2 p a a' = idT2 p 𝟙 a' a - idT2 p 𝟘 a' a := by
  simp only [idNDE2, idT2, sub_mul, sum_sub_distrib]

lemma pL_pos (hpos : ∀ a l m, 0 < pK2 p a l m) (a l : Bool) : 0 < pL p a l := by
  rw [pL]; linarith [hpos a l 𝟘, hpos a l 𝟙]

/-- Solve `x = c * y` for `y`. -/
private lemma eq_div_of_eq_mul' {x c y : ℝ} (hc : 0 < c) (h : x = c * y) : y = x / c := by
  rw [h, mul_div_cancel_left₀ _ hc.ne']

/-! ## `NDE(a, a', a)` -/

lemma nde2_eq_prob (a a' a'' : Bool) (q : RT2 → ℝ) :
    nde2 a a' a'' q = prob q (fun r => r.Y 𝟙 (r.M a' (r.L a'')) (r.L a) = 𝟙)
      - prob q (fun r => r.Y 𝟘 (r.M a' (r.L a'')) (r.L a) = 𝟙) := by
  simp only [nde2, ndeCoeff2, prob, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]

/-- **`Pr{Y(a_y, L(a), M(a', L(a))) = 1}` is identified under `eq:CW2`.** -/
theorem crossT2_identified {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) (hc : CW2 q)
    (hpos : ∀ a l m, 0 < pK2 p a l m) (aY a' a : Bool) :
    prob q (fun r => r.Y aY (r.M a' (r.L a)) (r.L a) = 𝟙) = idT2 p aY a' a := by
  rw [prob_split (fun r => r.L a), idT2]
  refine sum_congr rfl fun l _ => ?_
  rw [prob_split (fun r => r.M a' l)]
  refine sum_congr rfl fun m _ => ?_
  have hM : prob q (fun r => r.M a' l = m) = condM2 p a' l m := by
    have h := hc.2 a' a' l m l
    rw [probK2_eq hq, probL_eq hq] at h
    exact eq_div_of_eq_mul' (pL_pos hpos a' l) h
  have hY : prob q (fun r => r.Y aY m l = 𝟙) = condY2 p aY l m := by
    have h : p aY l m 𝟙 = pK2 p aY l m * prob q (fun r => r.Y aY m l = 𝟙) := by
      rw [← Fj2_obs hq aY l m 𝟙, obs2_eq_prob, ← probK2_eq hq, ← hc.1 aY aY aY l l m m l 𝟙]
      exact prob_congr fun r _ => and_assoc.symm
    exact eq_div_of_eq_mul' (hpos aY l m) h
  rw [show prob q (fun r => (r.Y aY (r.M a' (r.L a)) (r.L a) = 𝟙 ∧ r.L a = l) ∧ r.M a' l = m)
      = prob q (fun r => (r.L a = l ∧ r.M a' l = m) ∧ r.Y aY m l = 𝟙) from
      prob_congr fun r _ => by
        constructor
        · rintro ⟨⟨h, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, h⟩
        · rintro ⟨⟨rfl, rfl⟩, h⟩; exact ⟨⟨h, rfl⟩, rfl⟩,
    hc.1 aY a' a l l m m l 𝟙, hc.2 a' a l m l, probL_eq hq, hM, hY]
  ring

/-- **`NDE(a, a', a)` is identified under fully-joint randomization, `eq:CW2`
and consistency.** -/
theorem nde2_identified {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) (hc : CW2 q)
    (hpos : ∀ a l m, 0 < pK2 p a l m) (a a' : Bool) : nde2 a a' a q = idNDE2 p a a' := by
  rw [nde2_eq_prob, crossT2_identified hq hc hpos, crossT2_identified hq hc hpos, idNDE2_eq]

/-- **Remark 1, extended total randomization `totR2`.** -/
theorem nde2_identified_tot {qq : (RT2 → ℝ) × (RT2 → ℝ)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hqq : qq ∈ Ftot2 p) (hc : CW2 (mix2 lam qq))
    (hpos : ∀ a l m, 0 < pK2 p a l m) (a a' : Bool) :
    nde2 a a' a (mix2 lam qq) = idNDE2 p a a' := by
  have hm : mix2 lam qq ∈ Fjoint2 p := by rw [← mix2_image_Ftot2 hlam]; exact ⟨qq, hqq, rfl⟩
  exact nde2_identified hm hc hpos a a'

/-- **`NDE(a, a', a)` under partial-joint randomization `eq:Rsw2`.** -/
theorem nde2_identified_sw {qq : (RT2 → ℝ) × (RT2 → ℝ)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hqq : qq ∈ Fsw2 p) (hc : CW2 (mix2 lam qq))
    (hpos : ∀ a l m, 0 < pK2 p a l m) (a a' : Bool) :
    nde2 a a' a (mix2 lam qq) = idNDE2 p a a' := by
  have hm : mix2 lam qq ∈ Fjoint2 p := by rw [← mix2_image_Fsw2 hlam]; exact ⟨qq, hqq, rfl⟩
  exact nde2_identified hm hc hpos a a'

/-! ## `SDE(a_m, a_l)` -/

lemma sde2_eq_prob (am al : Bool) (Q : XRT2 → ℝ) :
    sde2 am al Q = prob Q (fun R => xY R 𝟙 am al = 𝟙) - prob Q (fun R => xY R 𝟘 am al = 𝟙) := by
  simp only [sde2, sdeCoeff2, prob, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]

/-- Under `sep2` and `eq:SW2sep` each term of `SDE(a_m, a_l)` factors into
diagonal marginals, with no observed data involved. -/
lemma xT2_factor {Q : XRT2 → ℝ} (hS : Sep2 Q) (hs : SW2sep Q) (aY aM aL : Bool) :
    prob Q (fun R => xY R aY aM aL = 𝟙)
      = ∑ l, ∑ m, prob Q (fun R => R.L aL aL aL = l) * prob Q (fun R => R.M aM aM aM l = m)
          * prob Q (fun R => R.Y aY aY aY m l = 𝟙) := by
  rw [prob_split (fun R => R.L aL aM aY)]
  refine sum_congr rfl fun l _ => ?_
  rw [prob_split (fun R => R.M aM aL aY l)]
  refine sum_congr rfl fun m _ => ?_
  rw [show prob Q (fun R => (xY R aY aM aL = 𝟙 ∧ R.L aL aM aY = l) ∧ R.M aM aL aY l = m)
      = prob Q (fun R => (R.L aL aM aY = l ∧ R.M aM aL aY l = m) ∧ R.Y aY aM aL m l = 𝟙) from
      prob_congr fun R _ => by
        simp only [xY]
        constructor
        · rintro ⟨⟨h, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, h⟩
        · rintro ⟨⟨rfl, rfl⟩, h⟩; exact ⟨⟨h, rfl⟩, rfl⟩,
    hs.1 aL aM aY l m l m 𝟙, hs.2 aL aM aY l l m, hS.1 aL aM aY l, hS.2.1 aL aM aY l m,
    hS.2.2 aL aM aY l m 𝟙]

/-- `Pr{L(a, a, a) = l} = Pr(L = l ∣ A = a)`. -/
lemma probLdiag {Q : XRT2 → ℝ} (hQ : Q ∈ FobsX2 p) (a l : Bool) :
    prob Q (fun R => R.L a a a = l) = pL p a l := by
  rw [prob_split (fun R => R.M a a a l), Fintype.sum_bool, probK_diag hQ, probK_diag hQ, pL,
    add_comm]

/-- **`Pr{Y(A^L = a_l, A^M = a_m, A^Y = a_y) = 1}` is identified** under
determinism, `sep2` and `eq:SW2sep`. -/
theorem xT2_identified {Q : XRT2 → ℝ} (hQ : Q ∈ FsepX2 p) (hs : SW2sep Q)
    (hpos : ∀ a l m, 0 < pK2 p a l m) (aY aM aL : Bool) :
    prob Q (fun R => xY R aY aM aL = 𝟙) = idT2 p aY aM aL := by
  rw [xT2_factor hQ.2 hs, idT2]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  have hM : prob Q (fun R => R.M aM aM aM l = m) = condM2 p aM l m := by
    have h := hs.2 aM aM aM l l m
    rw [probK_diag hQ.1, probLdiag hQ.1] at h
    exact eq_div_of_eq_mul' (pL_pos hpos aM l) h
  have hY : prob Q (fun R => R.Y aY aY aY m l = 𝟙) = condY2 p aY l m := by
    have h : p aY l m 𝟙 = pK2 p aY l m * prob Q (fun R => R.Y aY aY aY m l = 𝟙) := by
      rw [← hQ.1.2.2 aY l m 𝟙, xobs2_eq_prob, ← probK_diag hQ.1, ← hs.1 aY aY aY l m l m 𝟙]
      exact prob_congr fun R _ => and_assoc.symm
    exact eq_div_of_eq_mul' (hpos aY l m) h
  rw [probLdiag hQ.1, hM, hY]; ring

/-- **`SDE(a_m, a_l)` is identified, with the functional of `NDE(a_l, a_m, a_l)`**,
under determinism, `sep2` and `eq:SW2sep`, fully-joint randomization.  `sep2K`
is not assumed. -/
theorem sde2_identified {Q : XRT2 → ℝ} (hQ : Q ∈ FsepX2 p) (hs : SW2sep Q)
    (hpos : ∀ a l m, 0 < pK2 p a l m) (am al : Bool) : sde2 am al Q = idNDE2 p al am := by
  rw [sde2_eq_prob, xT2_identified hQ hs hpos, xT2_identified hQ hs hpos, idNDE2_eq]

/-- The same under `ILsep2`. -/
theorem sde2_identified_IL {Q : XRT2 → ℝ} (hQ : Q ∈ FjointX2 p) (hs : SW2sep Q)
    (hpos : ∀ a l m, 0 < pK2 p a l m) (am al : Bool) : sde2 am al Q = idNDE2 p al am :=
  sde2_identified (FpopX2_subset_FsepX2 (FjointX2_subset_FpopX2 hQ)) hs hpos am al

lemma mixX2_mem_FsepX2 {QQ : (XRT2 → ℝ) × (XRT2 → ℝ)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hQQ : QQ ∈ FtotSepX2 p lam) : mixX2 lam QQ ∈ FsepX2 p := by
  obtain ⟨hn0, hn1, hs0, hs1, ho0, ho1, htie, hS⟩ := hQQ
  have h0 : QQ.1 ∈ FobsX2 p := ⟨hn0, hs0, fun a l m y => by
    cases a
    · exact ho0 l m y
    · rw [htie]; exact ho1 l m y⟩
  have h1 : QQ.2 ∈ FobsX2 p := ⟨hn1, hs1, fun a l m y => by
    cases a
    · rw [← htie]; exact ho0 l m y
    · exact ho1 l m y⟩
  exact ⟨FobsX2_mix_mem h0 h1 hlam, hS⟩

/-- **Remark 2 in Setting II: `SDE(a_m, a_l)` under total randomization `totR2`**,
with `sep2` and `eq:SW2sep` on the population law. -/
theorem sde2_identified_tot {QQ : (XRT2 → ℝ) × (XRT2 → ℝ)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hQQ : QQ ∈ FtotSepX2 p lam) (hs : SW2sep (mixX2 lam QQ))
    (hpos : ∀ a l m, 0 < pK2 p a l m) (am al : Bool) :
    sde2 am al (mixX2 lam QQ) = idNDE2 p al am :=
  sde2_identified (mixX2_mem_FsepX2 hlam hQQ) hs hpos am al

/-- **`SDE(a_m, a_l)` under partial-joint randomization `eq:Rsw2`.** -/
theorem sde2_identified_sw {QQ : (XRT2 → ℝ) × (XRT2 → ℝ)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hQQ : QQ ∈ FswSepX2 p lam) (hs : SW2sep (mixX2 lam QQ))
    (hpos : ∀ a l m, 0 < pK2 p a l m) (am al : Bool) :
    sde2 am al (mixX2 lam QQ) = idNDE2 p al am :=
  sde2_identified_tot hlam (FswSepX2_subset_FtotSepX2 hQQ) hs hpos am al

/-! ## `sep2K` from the independence assumptions -/

/-- **`sep2`, `eq:SW2sep` and `eq:CW2` imply `sep2K`.** -/
theorem sep2K_of_cw2 {Q : XRT2 → ℝ} (hS : Sep2 Q) (hs : SW2sep Q) (hc : CW2ML Q) : Sep2K Q := by
  intro aL aM aY l m
  rw [hs.2 aL aM aY l l m, hS.1 aL aM aY l, hS.2.1 aL aM aY l m, hc aM aL l m l]

end Setting2
end SeparableBounds
