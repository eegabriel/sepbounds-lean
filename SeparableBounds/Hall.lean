import SeparableBounds.Basic

/-!
# Hall's theorem for real masses

Rows `i` carry mass `k i`, columns `j` have capacity `c j`, and a relation `E i j`
says which pairs may be matched.  If every set `S` of rows fits into the columns it
may use, `k(S) ≤ c(N(S))`, then all row mass can be placed on allowed pairs without
exceeding any capacity (`exists_flow`).  When the totals agree, the result is a coupling of
the two laws that lives on `E` (`exists_coupling`).

This is the only existence argument behind the sharpness of the bounds with unequal
indices (`SeparableBounds.Setting2.Transport`).

The proof is by induction on the number of rows and columns.  Take an allowed pair and
move as much mass along it as the condition permits.  Then the row is used up, or the
column is full, or some set `S` of rows fits exactly.  In the last case the problem splits
into `S` with its own columns, and the rest.
-/

namespace SeparableBounds

open Finset

section Hall

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The columns of `t` that some row of `S` may use. -/
def nbr (E : α → β → Prop) [∀ i j, Decidable (E i j)] (t : Finset β) (S : Finset α) :
    Finset β := t.filter fun j => ∃ i ∈ S, E i j

variable {E : α → β → Prop} [∀ i j, Decidable (E i j)]

omit [DecidableEq α] [DecidableEq β] in
lemma mem_nbr {t : Finset β} {S : Finset α} {j : β} :
    j ∈ nbr E t S ↔ j ∈ t ∧ ∃ i ∈ S, E i j := by simp [nbr]

omit [DecidableEq α] [DecidableEq β] in
lemma nbr_subset (t : Finset β) (S : Finset α) : nbr E t S ⊆ t := filter_subset _ _

/-- **Hall's theorem for real masses**, with capacities. -/
theorem exists_flow : ∀ (n : ℕ) (s : Finset α) (t : Finset β) (k : α → ℝ) (c : β → ℝ),
    s.card + t.card ≤ n → (∀ i, 0 ≤ k i) → (∀ j, 0 ≤ c j) →
    (∀ S ⊆ s, ∑ i ∈ S, k i ≤ ∑ j ∈ nbr E t S, c j) →
    ∃ π : α → β → ℝ, (∀ i j, 0 ≤ π i j) ∧ (∀ i j, ¬ (i ∈ s ∧ j ∈ t ∧ E i j) → π i j = 0) ∧
      (∀ i ∈ s, ∑ j ∈ t, π i j = k i) ∧ (∀ j ∈ t, ∑ i ∈ s, π i j ≤ c j) := by
  intro n
  induction n with
  | zero =>
    intro s t k c hn _ _ _
    have hs : s = ∅ := by rw [← card_eq_zero]; omega
    have ht : t = ∅ := by rw [← card_eq_zero]; omega
    subst hs; subst ht
    exact ⟨fun _ _ => 0, fun _ _ => le_refl 0, fun _ _ _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro s t k c hn hk hc hall
    -- a row without mass can be dropped
    have dropRow : ∀ (k' : α → ℝ) (c' : β → ℝ), (∀ i, 0 ≤ k' i) → (∀ j, 0 ≤ c' j) →
        (∀ S ⊆ s, ∑ i ∈ S, k' i ≤ ∑ j ∈ nbr E t S, c' j) → ∀ x ∈ s, k' x = 0 →
        ∃ π : α → β → ℝ, (∀ i j, 0 ≤ π i j) ∧
          (∀ i j, ¬ (i ∈ s ∧ j ∈ t ∧ E i j) → π i j = 0) ∧
          (∀ i ∈ s, ∑ j ∈ t, π i j = k' i) ∧ (∀ j ∈ t, ∑ i ∈ s, π i j ≤ c' j) := by
      intro k' c' hk' hc' hall' x hx hx0
      have hcard := card_erase_of_mem hx
      have hpos : 0 < s.card := card_pos.2 ⟨x, hx⟩
      obtain ⟨π, h0, hz, hr, hcol⟩ := ih (s.erase x) t k' c' (by omega) hk' hc'
        (fun S hS => hall' S (hS.trans (erase_subset _ _)))
      have hzx : ∀ j, π x j = 0 := fun j => hz x j (by simp)
      refine ⟨π, h0, fun i j h => hz i j fun ⟨a, b⟩ => h ⟨mem_of_mem_erase a, b⟩, ?_, ?_⟩
      · intro i hi
        by_cases hix : i = x
        · subst hix; rw [hx0]; exact sum_eq_zero fun j _ => hzx j
        · exact hr i (mem_erase.2 ⟨hix, hi⟩)
      · intro j hj
        rw [← add_sum_erase s _ hx, hzx, zero_add]; exact hcol j hj
    -- a column without capacity can be dropped
    have dropCol : ∀ (k' : α → ℝ) (c' : β → ℝ), (∀ i, 0 ≤ k' i) → (∀ j, 0 ≤ c' j) →
        (∀ S ⊆ s, ∑ i ∈ S, k' i ≤ ∑ j ∈ nbr E t S, c' j) → ∀ y ∈ t, c' y = 0 →
        ∃ π : α → β → ℝ, (∀ i j, 0 ≤ π i j) ∧
          (∀ i j, ¬ (i ∈ s ∧ j ∈ t ∧ E i j) → π i j = 0) ∧
          (∀ i ∈ s, ∑ j ∈ t, π i j = k' i) ∧ (∀ j ∈ t, ∑ i ∈ s, π i j ≤ c' j) := by
      intro k' c' hk' hc' hall' y hy hy0
      have hcard := card_erase_of_mem hy
      have hpos : 0 < t.card := card_pos.2 ⟨y, hy⟩
      obtain ⟨π, h0, hz, hr, hcol⟩ := ih s (t.erase y) k' c' (by omega) hk' hc'
        (fun S hS => by
          refine (hall' S hS).trans (le_of_eq ?_)
          symm
          refine sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
          · rw [mem_nbr] at hj ⊢; exact ⟨mem_of_mem_erase hj.1, hj.2⟩
          · rw [mem_nbr] at hj hj'
            have : j = y := by
              by_contra hne; exact hj' ⟨mem_erase.2 ⟨hne, hj.1⟩, hj.2⟩
            rw [this, hy0])
      have hzy : ∀ i, π i y = 0 := fun i => hz i y (by simp)
      refine ⟨π, h0, fun i j h => hz i j fun ⟨a, b, e⟩ => h ⟨a, mem_of_mem_erase b, e⟩, ?_, ?_⟩
      · intro i hi
        rw [← add_sum_erase t _ hy, hzy, zero_add]; exact hr i hi
      · intro j hj
        by_cases hjy : j = y
        · subst hjy; rw [hy0]; exact le_of_eq (sum_eq_zero fun i _ => hzy i)
        · exact hcol j (mem_erase.2 ⟨hjy, hj⟩)
    by_cases hs : s = ∅
    · subst hs
      exact ⟨fun _ _ => 0, fun _ _ => le_refl 0, fun _ _ _ => rfl, by simp, by simpa using fun j _ => hc j⟩
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hs
    by_cases hkx : k x = 0
    · exact dropRow k c hk hc hall x hx hkx
    -- the row `x` has an allowed column
    have hNx : ∃ y ∈ t, E x y := by
      by_contra hne
      have h := hall {x} (singleton_subset_iff.2 hx)
      have he : nbr E t {x} = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro j hj
        rw [mem_nbr] at hj; obtain ⟨hjt, i, hi, hE⟩ := hj
        rw [mem_singleton] at hi; subst hi; exact hne ⟨j, hjt, hE⟩
      rw [he, sum_singleton, sum_empty] at h
      exact hkx (le_antisymm h (hk x))
    obtain ⟨y, hy, hxy⟩ := hNx
    by_cases hcy : c y = 0
    · exact dropCol k c hk hc hall y hy hcy
    -- the sets of rows that limit how much can move along `(x, y)`
    set F := s.powerset.filter fun S => x ∉ S ∧ y ∈ nbr E t S with hF
    set sl : Finset α → ℝ := fun S => ∑ j ∈ nbr E t S, c j - ∑ i ∈ S, k i with hsl
    -- after moving `d`, combine a plan for the rest with the pair `(x, y)`
    have move : ∀ d : ℝ, 0 ≤ d → d ≤ k x → d ≤ c y → (∀ S ∈ F, d ≤ sl S) →
        (∀ S ⊆ s, ∑ i ∈ S, (if i = x then k i - d else k i)
          ≤ ∑ j ∈ nbr E t S, (if j = y then c j - d else c j)) := by
      intro d hd _ _ hF' S hS
      have e1 : ∑ i ∈ S, (if i = x then k i - d else k i)
          = ∑ i ∈ S, k i - if x ∈ S then d else 0 := by
        rw [← sum_ite_eq' S x (fun _ => d), ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by split_ifs <;> simp
      have e2 : ∑ j ∈ nbr E t S, (if j = y then c j - d else c j)
          = ∑ j ∈ nbr E t S, c j - if y ∈ nbr E t S then d else 0 := by
        rw [← sum_ite_eq' (nbr E t S) y (fun _ => d), ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [e1, e2]
      have h := hall S hS
      by_cases hxS : x ∈ S
      · have hyS : y ∈ nbr E t S := mem_nbr.2 ⟨hy, x, hxS, hxy⟩
        simp only [hxS, hyS, if_true]; linarith
      · by_cases hyS : y ∈ nbr E t S
        · have := hF' S (by rw [hF, mem_filter, mem_powerset]; exact ⟨hS, hxS, hyS⟩)
          simp only [hxS, hyS, if_true, if_false]; simp only [hsl] at this; linarith
        · simp only [hxS, hyS, if_false]; linarith
    have combine : ∀ d : ℝ, 0 ≤ d →
        (∃ π : α → β → ℝ, (∀ i j, 0 ≤ π i j) ∧
          (∀ i j, ¬ (i ∈ s ∧ j ∈ t ∧ E i j) → π i j = 0) ∧
          (∀ i ∈ s, ∑ j ∈ t, π i j = if i = x then k i - d else k i) ∧
          (∀ j ∈ t, ∑ i ∈ s, π i j ≤ if j = y then c j - d else c j)) →
        ∃ π : α → β → ℝ, (∀ i j, 0 ≤ π i j) ∧
          (∀ i j, ¬ (i ∈ s ∧ j ∈ t ∧ E i j) → π i j = 0) ∧
          (∀ i ∈ s, ∑ j ∈ t, π i j = k i) ∧ (∀ j ∈ t, ∑ i ∈ s, π i j ≤ c j) := by
      rintro d hd ⟨π, h0, hz, hr, hcol⟩
      refine ⟨fun i j => π i j + if i = x ∧ j = y then d else 0, fun i j => ?_, fun i j h => ?_,
        fun i hi => ?_, fun j hj => ?_⟩
      · have := h0 i j; dsimp only; split_ifs <;> linarith
      · dsimp only; rw [hz i j h, if_neg, add_zero]
        rintro ⟨rfl, rfl⟩; exact h ⟨hx, hy, hxy⟩
      · rw [sum_add_distrib, hr i hi]
        by_cases hix : i = x
        · simp [hix, hy]
        · simp [hix]
      · rw [sum_add_distrib]
        have h := hcol j hj
        by_cases hjy : j = y
        · simp only [hjy, if_true, and_true, sum_ite_eq', hx] at h ⊢; linarith
        · simp only [hjy, if_false, and_false, sum_const_zero, add_zero] at h ⊢; exact h
    -- if everything can move, a row or a column is used up
    set d0 := min (k x) (c y) with hd0
    have hd0' : 0 ≤ d0 := le_min (hk x) (hc y)
    have hk2 : ∀ d, d ≤ k x → ∀ i, 0 ≤ (if i = x then k i - d else k i) := fun d hd i => by
      split_ifs with h
      · subst h; linarith
      · exact hk i
    have hc2 : ∀ d, d ≤ c y → ∀ j, 0 ≤ (if j = y then c j - d else c j) := fun d hd j => by
      split_ifs with h
      · subst h; linarith
      · exact hc j
    by_cases hfree : ∀ S ∈ F, d0 ≤ sl S
    · have hm := move d0 hd0' (min_le_left _ _) (min_le_right _ _) hfree
      refine combine d0 hd0' ?_
      rcases min_choice (k x) (c y) with h | h
      · exact dropRow _ _ (hk2 d0 (min_le_left _ _)) (hc2 d0 (min_le_right _ _)) hm x hx
          (by simp [hd0, h])
      · exact dropCol _ _ (hk2 d0 (min_le_left _ _)) (hc2 d0 (min_le_right _ _)) hm y hy
          (by simp [hd0, h])
    -- otherwise some set of rows becomes tight, and the problem splits
    · push Not at hfree
      obtain ⟨S1, hS1, hlt1⟩ := hfree
      obtain ⟨S, hSF, hmin⟩ := exists_min_image F sl ⟨S1, hS1⟩
      have hltS : sl S < d0 := (hmin S1 hS1).trans_lt hlt1
      rw [hF, mem_filter, mem_powerset] at hSF
      obtain ⟨hSs, hxS, hyS⟩ := hSF
      have hd : 0 ≤ sl S := by simp only [hsl]; linarith [hall S hSs]
      have hdk : sl S ≤ k x := hltS.le.trans (min_le_left _ _)
      have hdc : sl S ≤ c y := hltS.le.trans (min_le_right _ _)
      have hm := move (sl S) hd hdk hdc hmin
      refine combine (sl S) hd ?_
      set k' : α → ℝ := fun i => if i = x then k i - sl S else k i with hk'
      set c' : β → ℝ := fun j => if j = y then c j - sl S else c j with hc'
      have hk0 : ∀ i, 0 ≤ k' i := hk2 _ hdk
      have hc0 : ∀ j, 0 ≤ c' j := hc2 _ hdc
      -- `S` is now tight
      have htight : ∑ i ∈ S, k' i = ∑ j ∈ nbr E t S, c' j := by
        have e1 : ∑ i ∈ S, k' i = ∑ i ∈ S, k i := sum_congr rfl fun i hi => by
          rw [hk']; simp only; rw [if_neg]; rintro rfl; exact hxS hi
        have e2 : ∑ j ∈ nbr E t S, c' j = ∑ j ∈ nbr E t S, c j - sl S := by
          rw [← add_sum_erase _ _ hyS, ← add_sum_erase (nbr E t S) c hyS]
          have : ∑ j ∈ (nbr E t S).erase y, c' j = ∑ j ∈ (nbr E t S).erase y, c j :=
            sum_congr rfl fun j hj => by simp [hc', ne_of_mem_erase hj]
          rw [this]; simp only [hc', if_true]; ring
        rw [e1, e2]; simp only [hsl]; ring
      have hSne : S.Nonempty := by
        obtain ⟨_, i, hi, _⟩ := mem_nbr.1 hyS; exact ⟨i, hi⟩
      have hcS : S.card < s.card := card_lt_card ⟨hSs, fun h => hxS (h hx)⟩
      have hcN : (nbr E t S).card ≤ t.card := card_le_card (nbr_subset t S)
      have hcD : (s \ S).card = s.card - S.card := card_sdiff_of_subset hSs
      have hcE : (t \ nbr E t S).card ≤ t.card := card_le_card sdiff_subset
      have hSp : 0 < S.card := card_pos.2 hSne
      obtain ⟨π1, a0, az, ar, ac⟩ := ih S (nbr E t S) k' c' (by omega) hk0 hc0 (fun S' hS' => by
        refine (hm S' (hS'.trans hSs)).trans (le_of_eq (sum_congr ?_ fun _ _ => rfl))
        ext j; simp only [mem_nbr]
        exact ⟨fun ⟨h, i, hi, e⟩ => ⟨⟨h, i, hS' hi, e⟩, i, hi, e⟩, fun ⟨h, e⟩ => ⟨h.1, e⟩⟩)
      obtain ⟨π2, b0, bz, br, bc⟩ := ih (s \ S) (t \ nbr E t S) k' c' (by omega) hk0 hc0
        (fun S' hS' => by
          have hdisj : Disjoint S' S := disjoint_of_subset_left hS' sdiff_disjoint
          have h := hm (S' ∪ S) (union_subset (hS'.trans sdiff_subset) hSs)
          have hN : nbr E t (S' ∪ S) = nbr E (t \ nbr E t S) S' ∪ nbr E t S := by
            ext j; simp only [mem_nbr, mem_union, mem_sdiff]
            constructor
            · rintro ⟨hj, i, hi | hi, e⟩
              · by_cases h' : ∃ i ∈ S, E i j
                · exact Or.inr ⟨hj, h'⟩
                · exact Or.inl ⟨⟨hj, fun h'' => h' h''.2⟩, i, hi, e⟩
              · exact Or.inr ⟨hj, i, hi, e⟩
            · rintro (⟨⟨hj, _⟩, i, hi, e⟩ | ⟨hj, i, hi, e⟩)
              · exact ⟨hj, i, Or.inl hi, e⟩
              · exact ⟨hj, i, Or.inr hi, e⟩
          have hd2 : Disjoint (nbr E (t \ nbr E t S) S') (nbr E t S) :=
            disjoint_of_subset_left (nbr_subset _ _) sdiff_disjoint
          rw [sum_union hdisj, hN, sum_union hd2] at h
          have : ∑ i ∈ S, k' i = ∑ j ∈ nbr E t S, c' j := htight
          simp only [hk', hc'] at this ⊢
          linarith)
      have hz1 : ∀ i j, (i ∉ S ∨ j ∉ nbr E t S) → π1 i j = 0 := fun i j h =>
        az i j fun ⟨a, b, _⟩ => h.elim (· a) (· b)
      have hz2 : ∀ i j, (i ∈ S ∨ j ∈ nbr E t S) → π2 i j = 0 := fun i j h =>
        bz i j fun ⟨a, b, _⟩ => h.elim (mem_sdiff.1 a).2 (mem_sdiff.1 b).2
      refine ⟨fun i j => π1 i j + π2 i j, fun i j => add_nonneg (a0 i j) (b0 i j),
        fun i j h => ?_, fun i hi => ?_, fun j hj => ?_⟩
      · dsimp only
        rw [az i j fun ⟨a, b, e⟩ => h ⟨hSs a, nbr_subset t S b, e⟩,
          bz i j fun ⟨a, b, e⟩ => h ⟨(mem_sdiff.1 a).1, (mem_sdiff.1 b).1, e⟩, add_zero]
      · rw [sum_add_distrib]
        by_cases hiS : i ∈ S
        · rw [sum_eq_zero fun j _ => hz2 i j (Or.inl hiS), add_zero]
          rw [← sum_subset (nbr_subset t S) fun j _ hj => hz1 i j (Or.inr hj)]
          exact ar i hiS
        · rw [sum_eq_zero fun j _ => hz1 i j (Or.inl hiS), zero_add]
          rw [← sum_subset (sdiff_subset : t \ nbr E t S ⊆ t) fun j hj hj' =>
            hz2 i j (Or.inr (by by_contra h; exact hj' (mem_sdiff.2 ⟨hj, h⟩)))]
          exact br i (mem_sdiff.2 ⟨hi, hiS⟩)
      · rw [sum_add_distrib]
        by_cases hjN : j ∈ nbr E t S
        · rw [sum_eq_zero (s := s) (f := fun i => π2 i j) fun i _ => hz2 i j (Or.inr hjN), add_zero]
          rw [← sum_subset hSs fun i _ hi => hz1 i j (Or.inl hi)]
          exact ac j hjN
        · rw [sum_eq_zero (s := s) (f := fun i => π1 i j) fun i _ => hz1 i j (Or.inr hjN), zero_add]
          rw [← sum_subset (sdiff_subset : s \ S ⊆ s) fun i hi hi' =>
            hz2 i j (Or.inl (by by_contra h; exact hi' (mem_sdiff.2 ⟨hi, h⟩)))]
          exact bc j (mem_sdiff.2 ⟨hj, hjN⟩)

variable [Fintype α] [Fintype β]

/-- **A coupling supported on `E`.**  If the totals agree and every set of rows fits into
its columns, there is a coupling of `k` and `c` that is zero off `E`. -/
theorem exists_coupling (k : α → ℝ) (c : β → ℝ) (hk : ∀ i, 0 ≤ k i) (hc : ∀ j, 0 ≤ c j)
    (htot : ∑ i, k i = ∑ j, c j)
    (hall : ∀ S : Finset α, ∑ i ∈ S, k i ≤ ∑ j ∈ univ.filter (fun j => ∃ i ∈ S, E i j), c j) :
    ∃ π : α → β → ℝ, (∀ i j, 0 ≤ π i j) ∧ (∀ i j, ¬ E i j → π i j = 0) ∧
      (∀ i, ∑ j, π i j = k i) ∧ (∀ j, ∑ i, π i j = c j) := by
  obtain ⟨π, h0, hz, hr, hcol⟩ := exists_flow (E := E) _ univ univ k c (le_refl _) hk hc
    (fun S _ => hall S)
  refine ⟨π, h0, fun i j h => hz i j fun h' => h h'.2.2, fun i => hr i (mem_univ i), ?_⟩
  have hsum : ∑ j, (c j - ∑ i, π i j) = 0 := by
    rw [sum_sub_distrib, sum_comm, ← htot, sum_congr rfl fun i _ => hr i (mem_univ i), sub_self]
  intro j
  have := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hcol j (mem_univ j))).1 hsum j
    (mem_univ j)
  linarith

end Hall

end SeparableBounds
