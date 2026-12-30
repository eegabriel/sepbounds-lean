import SeparableBounds.Setting2.Witness
import SeparableBounds.Hall

/-!
# Setting II: sharp bounds as a transport problem

Every natural effect of Setting II is a difference of two nested counterfactuals
`Y(y, L(l), M(m, L(k)))`.  For `NDE(a, a, a)` one of the two is identified, and
`SeparableBounds.Setting2.Witness` bounds the other.  In general neither is identified, and
this file treats the two together, for any such difference (`Nested`, `cost`).

**The reduction.**  Consistency ties a response type to the data only through what the
subject shows in each arm: a cell `i = ((l₀, m₀), y₀)` in arm 0 and a cell
`j = ((l₁, m₁), y₁)` in arm 1.  Given the pair `(i, j)`, the other coordinates are free.
`H` is the smallest value of the effect that a type with cells `(i, j)` can have.
Minimizing the effect over all compatible laws is then a transport problem: couple the
two arms' observed laws, at cost `H i j`.

**The certificate.**  A `Branch` is a constant and one integer per cell of each arm.  It
is *valid* if it lies below `H`, and then it is a lower bound on the effect for every
observed law.  A list of valid branches is *complete* if the following holds.  Take a
branch and a set `S` of cells of arm 0.  Raise the branch by one on `S`, and lower it by one
on the cells of arm 1 where that would exceed `H`.  The result lies below some branch
of the list.

**The theorem** (`transport_isLeast`).  If the list is valid and complete, its largest
branch is the sharp lower bound.  Take the largest branch at the given law.  If the cells
where it equals `H` can carry a coupling of the two arms, that coupling attains it.  If
not, Hall's theorem (`exists_coupling`) gives a set `S` for which the raised branch is
strictly larger, which contradicts the choice.

Validity and completeness are finite statements about integers.  Lean's kernel evaluates
them (`Cert`) for the direct effects in `SeparableBounds.Setting2.Theorem3` and for the
indirect effects in `SeparableBounds.Setting2.PathEffects`.
-/

namespace SeparableBounds
namespace Setting2

open Finset

/-! ## Effects as differences of two counterfactuals -/

/-- `1` or `0`. -/
def b2i (b : Bool) : ℤ := if b then 1 else 0

lemma b2i_mono {b b' : Bool} (h : b = true → b' = true) : b2i b ≤ b2i b' := by
  cases b <;> cases b' <;> simp_all [b2i]

/-- What a subject with response type `r` shows in arm `a`. -/
def cellOf (r : RT2) (a : Bool) : Cell := ((r.L a, r.M a (r.L a)), r.Y a (r.M a (r.L a)) (r.L a))

/-- The indices of the nested counterfactual `Y(y, L(l), M(m, L(k)))`, as in `eq:nested`. -/
structure Nested where
  /-- The exposure level that `Y` sees directly. -/
  y : Bool
  /-- The level at which `Y` sees `L`. -/
  l : Bool
  /-- The level that `M` sees directly. -/
  m : Bool
  /-- The level at which `M` sees `L`. -/
  k : Bool

/-- The value of the mediator in `s`. -/
def Nested.med (s : Nested) (r : RT2) : Bool := r.M s.m (r.L s.k)

/-- The value of the nested counterfactual `s` for a subject with response type `r`. -/
def Nested.val (s : Nested) (r : RT2) : Bool := r.Y s.y (s.med r) (r.L s.l)

/-- The contrast `s - t` at one response type. -/
def cost (s t : Nested) (r : RT2) : ℤ := b2i (s.val r) - b2i (t.val r)

/-- `L` and `M` of a response type with cells `i` in arm 0 and `j` in arm 1.  The two
values of `M(a, l)` that the cells do not determine are `x0` and `x1`. -/
def fillLM (i j : Cell) (x0 x1 : Bool) : RT2 where
  L := fun a => if a then j.1.1 else i.1.1
  M := fun a l => if a then (if l = j.1.1 then j.1.2 else x1) else (if l = i.1.1 then i.1.2 else x0)
  Y := fun _ _ _ => 𝟘

/-- A response type with cells `i` and `j`.  An outcome that the cells do not determine is
`1` where `t` reads it and `0` elsewhere, which makes `s - t` as small as possible. -/
def fill (t : Nested) (i j : Cell) (x0 x1 : Bool) : RT2 where
  L := (fillLM i j x0 x1).L
  M := (fillLM i j x0 x1).M
  Y := fun a m l =>
    if a = true ∧ (l, m) = j.1 then j.2 else if a = false ∧ (l, m) = i.1 then i.2
    else decide (a = t.y ∧ m = t.med (fillLM i j x0 x1) ∧ l = (fillLM i j x0 x1).L t.l)

/-- The better `x1`, given `x0`. -/
def bestX1 (s t : Nested) (i j : Cell) (x0 : Bool) : Bool :=
  decide (cost s t (fill t i j x0 𝟙) < cost s t (fill t i j x0 𝟘))

/-- The better `x0`. -/
def bestX0 (s t : Nested) (i j : Cell) : Bool :=
  decide (cost s t (fill t i j 𝟙 (bestX1 s t i j 𝟙)) < cost s t (fill t i j 𝟘 (bestX1 s t i j 𝟘)))

/-- The cheapest response type with cells `i` and `j`. -/
def best (s t : Nested) (i j : Cell) : RT2 :=
  fill t i j (bestX0 s t i j) (bestX1 s t i j (bestX0 s t i j))

/-- The transport cost. -/
def H (s t : Nested) (i j : Cell) : ℤ := cost s t (best s t i j)

lemma cellOf_fill_zero (t : Nested) (i j : Cell) (x0 x1 : Bool) :
    cellOf (fill t i j x0 x1) 𝟘 = i := by
  simp [cellOf, fill, fillLM]

lemma cellOf_fill_one (t : Nested) (i j : Cell) (x0 x1 : Bool) :
    cellOf (fill t i j x0 x1) 𝟙 = j := by
  simp [cellOf, fill, fillLM]

lemma H_le_fill (s t : Nested) (i j : Cell) (x0 x1 : Bool) :
    H s t i j ≤ cost s t (fill t i j x0 x1) := by
  have h1 : ∀ x0 x1, cost s t (fill t i j x0 (bestX1 s t i j x0))
      ≤ cost s t (fill t i j x0 x1) := by
    intro x0 x1
    unfold bestX1
    by_cases h : cost s t (fill t i j x0 𝟙) < cost s t (fill t i j x0 𝟘)
    · simp only [h, decide_true]; cases x1 <;> omega
    · simp only [h, decide_false]; cases x1 <;> omega
  refine le_trans ?_ (h1 x0 x1)
  unfold H best bestX0
  by_cases h : cost s t (fill t i j 𝟙 (bestX1 s t i j 𝟙))
      < cost s t (fill t i j 𝟘 (bestX1 s t i j 𝟘))
  · simp only [h, decide_true]; cases x0 <;> omega
  · simp only [h, decide_false]; cases x0 <;> omega

/-- Filling the free outcomes as `fill` does can only lower the contrast. -/
lemma cost_fill_le (s t : Nested) (r : RT2) :
    cost s t (fill t (cellOf r 𝟘) (cellOf r 𝟙) (r.M 𝟘 (!r.L 𝟘)) (r.M 𝟙 (!r.L 𝟙))) ≤
      cost s t r := by
  set f := fillLM (cellOf r 𝟘) (cellOf r 𝟙) (r.M 𝟘 (!r.L 𝟘)) (r.M 𝟙 (!r.L 𝟙)) with hf
  -- `L` and `M` are those of `r`
  have hL : f.L = r.L := by funext a; cases a <;> rfl
  have hM : f.M = r.M := by
    funext a l
    cases a
    · show (if l = r.L 𝟘 then r.M 𝟘 (r.L 𝟘) else r.M 𝟘 (!r.L 𝟘)) = r.M 𝟘 l
      cases l <;> cases h : r.L 𝟘 <;> simp
    · show (if l = r.L 𝟙 then r.M 𝟙 (r.L 𝟙) else r.M 𝟙 (!r.L 𝟙)) = r.M 𝟙 l
      cases l <;> cases h : r.L 𝟙 <;> simp
  set g := fill t (cellOf r 𝟘) (cellOf r 𝟙) (r.M 𝟘 (!r.L 𝟘)) (r.M 𝟙 (!r.L 𝟙)) with hg
  have hmed : ∀ u : Nested, u.med g = u.med r := fun u => by
    show f.M u.m (f.L u.k) = r.M u.m (r.L u.k); rw [hL, hM]
  have hmedf : t.med f = t.med r := by
    show f.M t.m (f.L t.k) = r.M t.m (r.L t.k); rw [hL, hM]
  have hval : ∀ u : Nested, u.val g = g.Y u.y (u.med r) (r.L u.l) := fun u => by
    show g.Y u.y (u.med g) (f.L u.l) = _; rw [hmed, hL]
  -- each outcome of `g` is the one of `r`, or `1` exactly where `t` reads it
  have hY : ∀ a m l, g.Y a m l = r.Y a m l ∨
      g.Y a m l = decide (a = t.y ∧ m = t.med r ∧ l = r.L t.l) := by
    intro a m l
    have e : g.Y a m l = if a = true ∧ (l, m) = (r.L 𝟙, r.M 𝟙 (r.L 𝟙)) then
        r.Y 𝟙 (r.M 𝟙 (r.L 𝟙)) (r.L 𝟙) else if a = false ∧ (l, m) = (r.L 𝟘, r.M 𝟘 (r.L 𝟘)) then
        r.Y 𝟘 (r.M 𝟘 (r.L 𝟘)) (r.L 𝟘) else decide (a = t.y ∧ m = t.med f ∧ l = f.L t.l) := rfl
    rw [e, hmedf, hL]
    split_ifs with h1 h2
    · obtain ⟨rfl, h⟩ := h1; simp only [Prod.mk.injEq] at h; left; rw [h.1, h.2]
    · obtain ⟨rfl, h⟩ := h2; simp only [Prod.mk.injEq] at h; left; rw [h.1, h.2]
    · right; rfl
  unfold cost
  rw [hval, hval]
  by_cases hst : s.y = t.y ∧ s.med r = t.med r ∧ r.L s.l = r.L t.l
  · have e1 : g.Y s.y (s.med r) (r.L s.l) = g.Y t.y (t.med r) (r.L t.l) := by
      rw [hst.1, hst.2.1, hst.2.2]
    have e2 : s.val r = t.val r := by
      unfold Nested.val; rw [hst.1, hst.2.1, hst.2.2]
    rw [e1, e2, sub_self, sub_self]
  · have h1 : b2i (g.Y s.y (s.med r) (r.L s.l)) ≤ b2i (s.val r) := by
      rcases hY s.y (s.med r) (r.L s.l) with h | h
      · rw [h]; exact le_refl _
      · rw [h, decide_eq_false hst]; exact b2i_mono (by simp)
    have h2 : b2i (t.val r) ≤ b2i (g.Y t.y (t.med r) (r.L t.l)) := by
      rcases hY t.y (t.med r) (r.L t.l) with h | h
      · rw [h]; exact le_refl _
      · rw [h, decide_eq_true ⟨rfl, rfl, rfl⟩]; exact b2i_mono (by simp)
    linarith

/-- **`H` is the least value of the contrast** among response types with given cells. -/
lemma H_le_cost (s t : Nested) (r : RT2) :
    H s t (cellOf r 𝟘) (cellOf r 𝟙) ≤ cost s t r :=
  (H_le_fill _ _ _ _ _ _).trans (cost_fill_le _ _ _)

/-! ## Branches -/

/-- A linear form in the observed law: a constant, and one integer for each cell of
arm 0 (`u`) and of arm 1 (`v`).  The cells `(l, m, y)` are listed as
`000, 001, 010, 011, 100, 101, 110, 111`. -/
structure Branch where
  /-- The constant. -/
  c : ℤ
  /-- Coefficients of the cells of arm 0. -/
  u : List ℤ
  /-- Coefficients of the cells of arm 1. -/
  v : List ℤ

/-- Position of a cell in the lists of a `Branch`. -/
def pos (i : Cell) : ℕ := (if i.1.1 then 4 else 0) + (if i.1.2 then 2 else 0) + (if i.2 then 1 else 0)

/-- Coefficient of a cell of arm 0, constant included. -/
def Branch.U (b : Branch) (i : Cell) : ℤ := b.c + b.u.getD (pos i) 0

/-- Coefficient of a cell of arm 1. -/
def Branch.V (b : Branch) (j : Cell) : ℤ := b.v.getD (pos j) 0

/-- The value of a branch at an observed law. -/
def Branch.eval (b : Branch) (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ i, (b.U i : ℝ) * cellMass p 𝟘 i + ∑ j, (b.V j : ℝ) * cellMass p 𝟙 j

/-- The eight cells, in the order of `pos`. -/
def cells : List Cell :=
  [((𝟘, 𝟘), 𝟘), ((𝟘, 𝟘), 𝟙), ((𝟘, 𝟙), 𝟘), ((𝟘, 𝟙), 𝟙),
   ((𝟙, 𝟘), 𝟘), ((𝟙, 𝟘), 𝟙), ((𝟙, 𝟙), 𝟘), ((𝟙, 𝟙), 𝟙)]

lemma mem_cells (i : Cell) : i ∈ cells := by revert i; decide

/-! ## The certificate, in a form the kernel evaluates quickly

Sets of cells are coded as the binary digits of a number, because Lean's kernel computes
with numbers natively. -/

/-- The set of cells coded by the binary digits of `n`. -/
def bits (n : ℕ) (i : Cell) : Bool := n.testBit (pos i)

/-- The code of a set of cells. -/
def mask (f : Cell → Bool) : ℕ :=
  (if f ((𝟘, 𝟘), 𝟘) then 1 else 0) + (if f ((𝟘, 𝟘), 𝟙) then 2 else 0) +
  (if f ((𝟘, 𝟙), 𝟘) then 4 else 0) + (if f ((𝟘, 𝟙), 𝟙) then 8 else 0) +
  (if f ((𝟙, 𝟘), 𝟘) then 16 else 0) + (if f ((𝟙, 𝟘), 𝟙) then 32 else 0) +
  (if f ((𝟙, 𝟙), 𝟘) then 64 else 0) + (if f ((𝟙, 𝟙), 𝟙) then 128 else 0)

lemma mask_spec (f : Cell → Bool) : mask f < 256 ∧ ∀ i, bits (mask f) i = f i := by
  unfold mask
  generalize h0 : f ((𝟘, 𝟘), 𝟘) = s0
  generalize h1 : f ((𝟘, 𝟘), 𝟙) = s1
  generalize h2 : f ((𝟘, 𝟙), 𝟘) = s2
  generalize h3 : f ((𝟘, 𝟙), 𝟙) = s3
  generalize h4 : f ((𝟙, 𝟘), 𝟘) = s4
  generalize h5 : f ((𝟙, 𝟘), 𝟙) = s5
  generalize h6 : f ((𝟙, 𝟙), 𝟘) = s6
  generalize h7 : f ((𝟙, 𝟙), 𝟙) = s7
  refine ⟨by cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;>
    cases s6 <;> cases s7 <;> decide, ?_⟩
  rintro ⟨⟨l, m⟩, y⟩
  cases l <;> cases m <;> cases y <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;>
    cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;>
    cases s6 <;> cases s7 <;> rfl

/-- `k n`, written so that the kernel computes `n` first. -/
def withNat (n : ℕ) (k : ℕ → Bool) : Bool := Nat.casesOn n (k 0) fun m => k (m + 1)

lemma withNat_eq (n : ℕ) (k : ℕ → Bool) : withNat n k = k n := by cases n <;> rfl

/-- A shift `d` for which `b` stays below `b'` when nothing is raised, except possibly on
cells that will be lowered. -/
def fits (b b' : Branch) (d : ℤ) : Bool :=
  (cells.all fun i => decide (b.U i + d ≤ b'.U i)) &&
  cells.all fun j => decide (b.V j - 1 ≤ b'.V j + d)

/-- The cells of arm 0 that may be raised. -/
def mayRaise (b b' : Branch) (d : ℤ) : ℕ := mask fun i => decide (b.U i + 1 + d ≤ b'.U i)

/-- The cells of arm 1 that must be lowered. -/
def mustLower (b b' : Branch) (d : ℤ) : ℕ := mask fun j => decide (¬ b.V j ≤ b'.V j + d)

/-- Is there an entry of `L` that allows raising `n` when `N` is lowered? -/
def allowed (n N : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  L.any fun x => Nat.beq (Nat.land n x.1) n && Nat.beq (Nat.land x.2 N) x.2

/-- Collect the pairs (`mayRaise`, `mustLower`) of all branches and shifts, then go on. -/
def collect (b : Branch) : List (Branch × ℤ) → List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], L, k => k L
  | (b', d) :: r, L, k =>
    if fits b b' d then
      withNat (mayRaise b b' d) fun A => withNat (mustLower b b' d) fun C =>
        collect b r ((A, C) :: L) k
    else collect b r L k

/-- The union of the masks `ts` over the digits of `n`. -/
def unionOf (n : ℕ) (t0 t1 t2 t3 t4 t5 t6 t7 : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (bif n.testBit 0 then t0 else 0) (bif n.testBit 1 then t1 else 0))
    (Nat.lor (bif n.testBit 2 then t2 else 0) (bif n.testBit 3 then t3 else 0)))
    (Nat.lor (Nat.lor (bif n.testBit 4 then t4 else 0) (bif n.testBit 5 then t5 else 0))
    (Nat.lor (bif n.testBit 6 then t6 else 0) (bif n.testBit 7 then t7 else 0)))

/-- The cells of arm 1 where the branch equals the cost, for one cell of arm 0. -/
def tight (h : Cell → Cell → ℤ) (b : Branch) (i : Cell) : ℕ :=
  mask fun j => decide (b.U i + b.V j = h i j)

/-- Completeness at one branch. -/
def completeAt (h : Cell → Cell → ℤ) (Bs : List Branch) (b : Branch) : Bool :=
  withNat (tight h b ((𝟘, 𝟘), 𝟘)) fun t0 => withNat (tight h b ((𝟘, 𝟘), 𝟙)) fun t1 =>
  withNat (tight h b ((𝟘, 𝟙), 𝟘)) fun t2 => withNat (tight h b ((𝟘, 𝟙), 𝟙)) fun t3 =>
  withNat (tight h b ((𝟙, 𝟘), 𝟘)) fun t4 => withNat (tight h b ((𝟙, 𝟘), 𝟙)) fun t5 =>
  withNat (tight h b ((𝟙, 𝟙), 𝟘)) fun t6 => withNat (tight h b ((𝟙, 𝟙), 𝟙)) fun t7 =>
  collect b (Bs.flatMap fun b' => [-3, -2, -1, 0, 1, 2, 3].map fun d => (b', d)) [] fun L =>
    (List.range 256).all fun n =>
      withNat (unionOf n t0 t1 t2 t3 t4 t5 t6 t7) fun N => allowed n N L

/-- **The certificate**: every branch of `Bs` lies below `h`, and `Bs` is complete. -/
def Cert (h : Cell → Cell → ℤ) (Bs : List Branch) : Bool :=
  (Bs.all fun b => cells.all fun i => cells.all fun j => decide (b.U i + b.V j ≤ h i j)) &&
  Bs.all fun b => completeAt h Bs b

lemma collect_spec (b : Branch) (k : List (ℕ × ℕ) → Bool) :
    ∀ (r : List (Branch × ℤ)) (L : List (ℕ × ℕ)), collect b r L k = true →
      ∃ L', k L' = true ∧ ∀ x ∈ L', x ∈ L ∨ ∃ y ∈ r, fits b y.1 y.2 = true ∧
        x = (mayRaise b y.1 y.2, mustLower b y.1 y.2)
  | [], L, h => ⟨L, h, fun x hx => Or.inl hx⟩
  | (b', d) :: r, L, h => by
    rw [collect] at h
    by_cases hf : fits b b' d = true
    · rw [if_pos hf, withNat_eq, withNat_eq] at h
      obtain ⟨L', hk, hL⟩ := collect_spec b k r _ h
      refine ⟨L', hk, fun x hx => ?_⟩
      rcases hL x hx with h' | ⟨y, hy, h'⟩
      · rcases List.mem_cons.1 h' with rfl | h''
        · exact Or.inr ⟨(b', d), by simp, hf, rfl⟩
        · exact Or.inl h''
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h'⟩
    · rw [if_neg hf] at h
      obtain ⟨L', hk, hL⟩ := collect_spec b k r _ h
      refine ⟨L', hk, fun x hx => ?_⟩
      rcases hL x hx with h' | ⟨y, hy, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h'⟩

lemma land_testBit {n A : ℕ} (h : Nat.beq (Nat.land n A) n = true) {m : ℕ}
    (hm : n.testBit m = true) : A.testBit m = true := by
  have e : n &&& A = n := Nat.eq_of_beq_eq_true h
  have := congrArg (fun z => Nat.testBit z m) e
  simp only [Nat.testBit_and, hm, Bool.true_and] at this
  exact this

lemma unionOf_testBit {n m : ℕ} (t : Cell → ℕ)
    (h : (unionOf n (t ((𝟘, 𝟘), 𝟘)) (t ((𝟘, 𝟘), 𝟙)) (t ((𝟘, 𝟙), 𝟘)) (t ((𝟘, 𝟙), 𝟙))
      (t ((𝟙, 𝟘), 𝟘)) (t ((𝟙, 𝟘), 𝟙)) (t ((𝟙, 𝟙), 𝟘)) (t ((𝟙, 𝟙), 𝟙))).testBit m = true) :
    ∃ i, bits n i = true ∧ (t i).testBit m = true := by
  have key : ∀ (i : Cell), (bif n.testBit (pos i) then t i else 0).testBit m = true →
      ∃ i, bits n i = true ∧ (t i).testBit m = true := by
    intro i hi
    by_cases hn : n.testBit (pos i) = true
    · rw [hn] at hi; exact ⟨i, hn, hi⟩
    · rw [Bool.not_eq_true] at hn; rw [hn] at hi; simp at hi
  have hor : ∀ a b : ℕ, (Nat.lor a b).testBit m = (a.testBit m || b.testBit m) :=
    fun a b => Nat.testBit_or a b m
  simp only [unionOf, hor, Bool.or_eq_true] at h
  rcases h with ((h | h) | (h | h)) | ((h | h) | (h | h))
  · exact key ((𝟘, 𝟘), 𝟘) h
  · exact key ((𝟘, 𝟘), 𝟙) h
  · exact key ((𝟘, 𝟙), 𝟘) h
  · exact key ((𝟘, 𝟙), 𝟙) h
  · exact key ((𝟙, 𝟘), 𝟘) h
  · exact key ((𝟙, 𝟘), 𝟙) h
  · exact key ((𝟙, 𝟙), 𝟘) h
  · exact key ((𝟙, 𝟙), 𝟙) h

/-- What the certificate says: raise any branch by one on `S` and lower it by one on the
cells where that would exceed `h`; the result lies below a branch of the list. -/
lemma Cert.complete {h : Cell → Cell → ℤ} {Bs : List Branch} (hc : Cert h Bs = true)
    {b : Branch} (hb : b ∈ Bs) (S T : Cell → Bool)
    (hT : ∀ i j, S i = true → b.U i + b.V j = h i j → T j = true) :
    ∃ b' ∈ Bs, ∀ i j, b.U i + b2i (S i) + (b.V j - b2i (T j)) ≤ b'.U i + b'.V j := by
  rw [Cert, Bool.and_eq_true] at hc
  have h1 := List.all_eq_true.1 hc.2 b hb
  simp only [completeAt, withNat_eq] at h1
  obtain ⟨L, hL, hmem⟩ := collect_spec b _ _ _ h1
  obtain ⟨hn, hbits⟩ := mask_spec S
  have h2 := List.all_eq_true.1 hL (mask S) (List.mem_range.2 hn)
  obtain ⟨x, hx, h3⟩ := List.any_eq_true.1 h2
  rw [Bool.and_eq_true] at h3
  rcases hmem x hx with h' | ⟨⟨b', d⟩, hy, hf, rfl⟩
  · simp at h'
  obtain ⟨b'', hb'', hy'⟩ := List.mem_flatMap.1 hy
  obtain ⟨d', _, he⟩ := List.mem_map.1 hy'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨b'', hb'', fun i j => ?_⟩
  rw [fits, Bool.and_eq_true] at hf
  have f1 := of_decide_eq_true (List.all_eq_true.1 hf.1 i (mem_cells i))
  have f2 := of_decide_eq_true (List.all_eq_true.1 hf.2 j (mem_cells j))
  have g1 : b.U i + b2i (S i) + d' ≤ b''.U i := by
    cases hS : S i
    · simpa [b2i] using f1
    · have h4 : bits (mask S) i = true := by rw [hbits, hS]
      have h5 : bits (mayRaise b b'' d') i = true := land_testBit h3.1 h4
      rw [mayRaise, (mask_spec _).2] at h5
      simpa [b2i] using of_decide_eq_true h5
  have g2 : b.V j - b2i (T j) ≤ b''.V j + d' := by
    by_cases hV : b.V j ≤ b''.V j + d'
    · have : 0 ≤ b2i (T j) := by unfold b2i; split_ifs <;> decide
      linarith
    · have h4 : bits (mustLower b b'' d') j = true := by
        rw [mustLower, (mask_spec _).2]; exact decide_eq_true hV
      have h5 := land_testBit h3.2 h4
      obtain ⟨i', hi', h6⟩ := unionOf_testBit (tight h b) h5
      have h7 : bits (tight h b i') j = true := h6
      rw [tight, (mask_spec _).2] at h7
      rw [hbits] at hi'
      rw [hT i' j hi' (of_decide_eq_true h7)]
      simpa [b2i] using f2
  linarith

/-! ## The transport theorem -/

variable {p : Bool → Bool → Bool → Bool → ℝ}

lemma cellMass_nonneg (hp : IsObs2 p) (a : Bool) (i : Cell) : 0 ≤ cellMass p a i :=
  hp.nonneg _ _ _ _

/-- The cost of a law. -/
def total (s t : Nested) (q : RT2 → ℝ) : ℝ := ∑ r, (cost s t r : ℝ) * q r

lemma total_eq_prob (s t : Nested) (q : RT2 → ℝ) :
    total s t q = prob q (fun r => s.val r = 𝟙) - prob q (fun r => t.val r = 𝟙) := by
  rw [total, prob, prob, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold cost
  cases s.val r <;> cases t.val r <;> simp [b2i]

/-- Exchanging the two counterfactuals changes the sign, so an upper bound on `s - t` is a
lower bound on `t - s`. -/
lemma total_swap (s t : Nested) (q : RT2 → ℝ) : total t s q = -total s t q := by
  rw [total_eq_prob, total_eq_prob]; ring

/-- Under a compatible law, the cell shown in arm `a` has the observed law of arm `a`. -/
lemma sum_cellOf {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) (a : Bool) (f : Cell → ℝ) :
    ∑ r, f (cellOf r a) * q r = ∑ i, f i * cellMass p a i := by
  rw [← sum_push_gen (fun r => cellOf r a) q f]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rcases i with ⟨⟨l, m⟩, y⟩
  rw [show cellMass p a ((l, m), y) = p a l m y from rfl, ← Fj2_obs hq a l m y, obs2, obsCell2,
    sum_filter]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  simp only [cellOf, Prod.mk.injEq, eq_iff_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; exact ⟨rfl, rfl, h3⟩
  · rintro ⟨h1, h2, h3⟩; subst h1; subst h2; exact ⟨⟨rfl, rfl⟩, h3⟩

/-- **Validity.**  A branch below `H` is a lower bound for every compatible law. -/
theorem eval_le_total {s t : Nested} {b : Branch}
    (hb : ∀ i j, b.U i + b.V j ≤ H s t i j) {q : RT2 → ℝ} (hq : q ∈ Fjoint2 p) :
    b.eval p ≤ total s t q := by
  rw [Branch.eval, ← sum_cellOf hq 𝟘 fun i => (b.U i : ℝ), ← sum_cellOf hq 𝟙 fun j => (b.V j : ℝ),
    ← sum_add_distrib, total]
  refine sum_le_sum fun r _ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Fj2_nonneg hq r)
  exact_mod_cast (hb _ _).trans (H_le_cost s t r)

/-- A coupling of the two arms gives a compatible law with the same cost. -/
theorem exists_law (hp : IsObs2 p) (s t : Nested) {π : Cell → Cell → ℝ}
    (h0 : ∀ i j, 0 ≤ π i j) (hrow : ∀ i, ∑ j, π i j = cellMass p 𝟘 i)
    (hcol : ∀ j, ∑ i, π i j = cellMass p 𝟙 j) :
    ∃ q ∈ Fjoint2 p, total s t q = ∑ i, ∑ j, (H s t i j : ℝ) * π i j := by
  set f : Cell × Cell → RT2 := fun ij => best s t ij.1 ij.2 with hf
  refine ⟨fun r => ∑ ij : Cell × Cell, if f ij = r then π ij.1 ij.2 else 0,
    ⟨fun r => sum_nonneg fun ij _ => by split_ifs <;> simp [h0], ?_, fun a l m y => ?_⟩, ?_⟩
  · rw [sum_push_total f fun ij => π ij.1 ij.2, Fintype.sum_prod_type]
    simp only [hrow]; exact cellMass_total hp _
  · rw [obs2, sum_push_mem_gen (obsCell2 a l m y) f fun ij => π ij.1 ij.2, Fintype.sum_prod_type]
    have hmem : ∀ i j, f (i, j) ∈ obsCell2 a l m y ↔ (if a then j else i) = ((l, m), y) := by
      intro i j
      have hc : cellOf (f (i, j)) a = if a then j else i := by
        cases a
        · exact cellOf_fill_zero _ _ _ _ _
        · exact cellOf_fill_one _ _ _ _ _
      rw [← hc, obsCell2, mem_filter]
      simp only [mem_univ, true_and, cellOf, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩; subst h1; subst h2; exact ⟨⟨rfl, rfl⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; exact ⟨rfl, rfl, h3⟩
    simp only [hmem]
    cases a
    · simp [hrow, cellMass]
    · rw [sum_comm]; simp [hcol, cellMass]
  · rw [total, sum_push_gen f (fun ij => π ij.1 ij.2) fun r => (cost s t r : ℝ),
      Fintype.sum_prod_type]
    rfl

/-- **The transport theorem.**  If the certificate holds, the largest branch is attained
by a compatible law, and no compatible law goes below any branch. -/
theorem transport_isLeast (hp : IsObs2 p) {s t : Nested} {Bs : List Branch}
    (hne : Bs ≠ []) (hcert : Cert (H s t) Bs = true) :
    ∃ b ∈ Bs, (∀ b' ∈ Bs, b'.eval p ≤ b.eval p) ∧
      IsLeast {z | ∃ q ∈ Fjoint2 p, total s t q = z} (b.eval p) := by
  have hval := hcert
  rw [Cert, Bool.and_eq_true] at hval
  replace hval := hval.1
  have hval' : ∀ b ∈ Bs, ∀ i j, b.U i + b.V j ≤ H s t i j := fun b hb i j => by
    have h1 := List.all_eq_true.1 hval b hb
    have h2 := List.all_eq_true.1 h1 i (mem_cells i)
    simpa using List.all_eq_true.1 h2 j (mem_cells j)
  obtain ⟨b, hb, hmax⟩ : ∃ b ∈ Bs, ∀ b' ∈ Bs, b'.eval p ≤ b.eval p := by
    clear hval hcert hval'
    induction Bs with
    | nil => exact absurd rfl hne
    | cons x xs ih =>
      by_cases hx : xs = []
      · subst hx; exact ⟨x, by simp, by simp⟩
      · obtain ⟨b, hb, hm⟩ := ih hx
        by_cases h : x.eval p ≤ b.eval p
        · exact ⟨b, List.mem_cons_of_mem _ hb, by
            intro b' hb'; rcases List.mem_cons.1 hb' with rfl | h'
            · exact h
            · exact hm b' h'⟩
        · refine ⟨x, by simp, ?_⟩
          intro b' hb'; rcases List.mem_cons.1 hb' with rfl | h'
          · exact le_refl _
          · exact (hm b' h').trans (not_le.1 h).le
  refine ⟨b, hb, hmax, ?_, ?_⟩
  swap
  · rintro t ⟨q, hq, rfl⟩; exact eval_le_total (hval' b hb) hq
  have T0 := cellMass_total hp 𝟘
  have T1 := cellMass_total hp 𝟙
  -- the cells where the branch equals the cost can carry a coupling
  obtain ⟨π, h0, hz, hrow, hcol⟩ := exists_coupling
    (E := fun i j => b.U i + b.V j = H s t i j)
    (cellMass p 𝟘) (cellMass p 𝟙) (cellMass_nonneg hp 𝟘) (cellMass_nonneg hp 𝟙) (by rw [T0, T1])
    (by
      intro S
      by_contra hlt
      rw [not_le] at hlt
      set T : Cell → Bool := fun j => decide (∃ i ∈ S, b.U i + b.V j = H s t i j) with hT
      obtain ⟨b', hb', hle⟩ := Cert.complete hcert hb (fun i => decide (i ∈ S)) T (fun i j hi e => by
        rw [hT]; exact decide_eq_true ⟨i, of_decide_eq_true hi, e⟩)
      -- average the inequality over the product of the two arms' laws
      have havg : ∑ i, ∑ j, ((b.U i : ℝ) + (b2i (decide (i ∈ S)) : ℝ) +
            ((b.V j : ℝ) - (b2i (T j) : ℝ))) * (cellMass p 𝟘 i * cellMass p 𝟙 j)
          ≤ ∑ i, ∑ j, ((b'.U i : ℝ) + (b'.V j : ℝ)) * (cellMass p 𝟘 i * cellMass p 𝟙 j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast hle i j) (mul_nonneg (cellMass_nonneg hp _ _) (cellMass_nonneg hp _ _))
      have hprod : ∀ f g : Cell → ℝ, ∑ i, ∑ j, (f i + g j) * (cellMass p 𝟘 i * cellMass p 𝟙 j)
          = ∑ i, f i * cellMass p 𝟘 i + ∑ j, g j * cellMass p 𝟙 j := by
        intro f g
        have e : ∀ i, ∑ j, (f i + g j) * (cellMass p 𝟘 i * cellMass p 𝟙 j)
            = f i * cellMass p 𝟘 i + cellMass p 𝟘 i * ∑ j, g j * cellMass p 𝟙 j := by
          intro i
          have : ∀ j, (f i + g j) * (cellMass p 𝟘 i * cellMass p 𝟙 j)
              = f i * cellMass p 𝟘 i * cellMass p 𝟙 j
                + cellMass p 𝟘 i * (g j * cellMass p 𝟙 j) := fun j => by ring
          rw [sum_congr rfl fun j _ => this j, sum_add_distrib, ← mul_sum, ← mul_sum, T1, mul_one]
        rw [sum_congr rfl fun i _ => e i, sum_add_distrib, ← sum_mul, T0, one_mul]
      rw [hprod (fun i => (b.U i : ℝ) + (b2i (decide (i ∈ S)) : ℝ))
          (fun j => (b.V j : ℝ) - (b2i (T j) : ℝ)), hprod (fun i => (b'.U i : ℝ))
          (fun j => (b'.V j : ℝ))] at havg
      simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib] at havg
      have e1 : ∑ i, (b2i (decide (i ∈ S)) : ℝ) * cellMass p 𝟘 i = ∑ i ∈ S, cellMass p 𝟘 i := by
        rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
        rw [sum_eq_zero (s := univ.filter fun i => ¬ i ∈ S) fun i hi => by
          simp [b2i, (mem_filter.1 hi).2], add_zero]
        refine sum_congr (by ext; simp) fun i hi => ?_
        simp [b2i, hi]
      have e2 : ∑ j, (b2i (T j) : ℝ) * cellMass p 𝟙 j
          = ∑ j ∈ univ.filter (fun j => ∃ i ∈ S, b.U i + b.V j = H s t i j),
              cellMass p 𝟙 j := by
        rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : ∃ i ∈ S, b.U i + b.V j = H s t i j 
        · rw [if_pos h, hT]; simp only [decide_eq_true h, b2i, if_true]; norm_num
        · rw [if_neg h, hT]; simp only [decide_eq_false h, b2i, Bool.false_eq_true, if_false]; norm_num
      have hb'' := hmax b' hb'
      rw [Branch.eval, Branch.eval] at hb''
      rw [e1, e2] at havg
      linarith)
  obtain ⟨q, hq, hv⟩ := exists_law hp s t h0 hrow hcol
  refine ⟨q, hq, ?_⟩
  rw [hv]
  have e : ∀ i j, (H s t i j : ℝ) * π i j = (b.U i : ℝ) * π i j + (b.V j : ℝ) * π i j := by
    intro i j
    by_cases h : b.U i + b.V j = H s t i j
    · rw [← h]; push_cast; ring
    · rw [hz i j h]; ring
  simp only [e, sum_add_distrib]
  rw [Branch.eval]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [← mul_sum, hrow]
  · rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [← mul_sum, hcol]

end Setting2
end SeparableBounds
