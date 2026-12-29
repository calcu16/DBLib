/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Order.IsBotOne
public import Mathlib.Order.CompleteLattice.Lemmas
public import Mathlib.Order.Prod.Lex.Basic

/-!
The lexicographic product of two semirings, used to rank values by the first component and to
aggregate the second component among the values of best rank.

The first semiring `α` is linearly ordered and its `+` takes the larger value. The second semiring
`β` is canonically ordered. In `Ranked α β`, `+` keeps the pair of larger rank and adds the second
components on a tie. `*` multiplies componentwise, returning `0` when the ranks multiply to `0`.
Multiplying ranks by a nonzero rank must be strictly monotone, so that distinct ranks stay
distinct.

Key declarations:

* `Ranked`, with its semiring operations, complete lattice and monotonicity
-/

@[expose] public section

/-- A complete lattice on a lexicographic product: the supremum takes the supremum of the first
components, and then of the second components paired with it. -/
instance Prod.Lex.completeLatticeOfComplete {α β : Type*} [CompleteLattice α] [CompleteLattice β] :
    CompleteLattice (α ×ₗ β) :=
  letI : SupSet (α ×ₗ β) := ⟨fun s ↦
    let a := sSup ((fun x ↦ (ofLex x).1) '' s)
    toLex (a, sSup {b | toLex (a, b) ∈ s})⟩
  completeLatticeOfSup _ fun s ↦ by
    constructor
    · intro x hx
      have h : (ofLex x).1 ≤ sSup ((fun x ↦ (ofLex x).1) '' s) := le_sSup ⟨x, hx, rfl⟩
      refine Prod.Lex.le_iff'.2 ⟨h, fun heq ↦ le_sSup ?_⟩
      have e : (ofLex x).1 = sSup ((fun x ↦ (ofLex x).1) '' s) := heq
      exact e ▸ hx
    · intro u hu
      have h : sSup ((fun x ↦ (ofLex x).1) '' s) ≤ (ofLex u).1 :=
        sSup_le fun _ ⟨x, hx, e⟩ ↦ e ▸ (Prod.Lex.le_iff'.1 (hu hx)).1
      exact Prod.Lex.le_iff'.2 ⟨h, fun heq ↦
        sSup_le fun _ hb ↦ (Prod.Lex.le_iff'.1 (hu hb)).2 heq⟩

/-- A semiring whose elements rank values: `+` takes the larger rank, and multiplying by a
nonzero rank keeps distinct ranks distinct. -/
class RankSemiring (α : Type*) [NonUnitalNonAssocSemiring α] [LinearOrder α] : Prop where
  /-- Adding ranks takes the larger one. -/
  add_eq_max (a b : α) : a + b = max a b
  /-- Multiplying on the right by a nonzero rank is strictly monotone. -/
  mul_lt_mul_right' {a b c : α} : a < b → c ≠ 0 → a * c < b * c
  /-- Multiplying on the left by a nonzero rank is strictly monotone. -/
  mul_lt_mul_left' {a b c : α} : a < b → c ≠ 0 → c * a < c * b

/-- Pairs of a rank and a value aggregated among the best ranks. -/
def Ranked (α β : Type*) : Type _ := α × β

namespace Ranked

variable {α β : Type*}

/-- The pair with the given rank and value. -/
def mk (a : α) (b : β) : Ranked α β := (a, b)

/-- The rank. -/
def rank (x : Ranked α β) : α := x.1

/-- The aggregated value. -/
def value (x : Ranked α β) : β := x.2

@[ext] theorem ext {x y : Ranked α β} (hr : x.rank = y.rank) (hv : x.value = y.value) : x = y :=
  Prod.ext hr hv

instance [DecidableEq α] [DecidableEq β] : DecidableEq (Ranked α β) :=
  inferInstanceAs (DecidableEq (α × β))

instance [CompleteLattice α] [CompleteLattice β] : CompleteLattice (Ranked α β) :=
  inferInstanceAs (CompleteLattice (α ×ₗ β))

/-- Pairs are ordered by rank first, and by value among equal ranks. -/
theorem le_def [CompleteLattice α] [CompleteLattice β] {x y : Ranked α β} :
    x ≤ y ↔ x.rank < y.rank ∨ x.rank = y.rank ∧ x.value ≤ y.value :=
  Prod.Lex.le_iff

instance [Zero α] [Zero β] : Zero (Ranked α β) := ⟨mk 0 0⟩

section Add

variable [LinearOrder α] [Add β]

/-- Keep the better rank, adding the values on a tie. -/
instance : Add (Ranked α β) :=
  ⟨fun x y ↦
    if x.rank < y.rank then y
    else if y.rank < x.rank then x
    else mk x.rank (x.value + y.value)⟩

theorem add_of_lt {x y : Ranked α β} (h : x.rank < y.rank) : x + y = y := ite_eq_left h

theorem add_of_gt {x y : Ranked α β} (h : y.rank < x.rank) : x + y = x :=
  (ite_eq_right h.not_gt).trans (ite_eq_left h)

theorem add_of_eq {x y : Ranked α β} (h : x.rank = y.rank) :
    x + y = mk x.rank (x.value + y.value) :=
  (ite_eq_right h.not_lt).trans (ite_eq_right h.symm.not_lt)

theorem rank_add (x y : Ranked α β) : (x + y).rank = max x.rank y.rank := by
  rcases lt_trichotomy x.rank y.rank with h | h | h
  · rw [add_of_lt h, max_eq_right h.le]
  · rw [add_of_eq h, ← h, max_self]; rfl
  · rw [add_of_gt h, max_eq_left h.le]

end Add

section Mul

variable [Mul α] [Zero α] [DecidableEq α] [Mul β] [Zero β]

/-- Multiply componentwise, returning `0` when there is no rank. -/
instance : Mul (Ranked α β) :=
  ⟨fun x y ↦ if x.rank * y.rank = 0 then 0 else mk (x.rank * y.rank) (x.value * y.value)⟩

theorem mul_of_zero {x y : Ranked α β} (h : x.rank * y.rank = 0) : x * y = 0 := ite_eq_left h

theorem mul_of_ne {x y : Ranked α β} (h : x.rank * y.rank ≠ 0) :
    x * y = mk (x.rank * y.rank) (x.value * y.value) :=
  ite_eq_right h

theorem rank_mul (x y : Ranked α β) : (x * y).rank = x.rank * y.rank := by
  change rank (ite _ _ _) = _
  split
  · next h => exact h.symm
  · rfl

end Mul

section Semiring

variable [NonUnitalNonAssocSemiring α] [LinearOrder α] [IsBotZeroClass α] [RankSemiring α]
variable [NonUnitalNonAssocSemiring β]

omit [NonUnitalNonAssocSemiring α] [IsBotZeroClass α] [RankSemiring α] in
/-- Addition is commutative. -/
theorem add_comm' (x y : Ranked α β) : x + y = y + x := by
  rcases lt_trichotomy x.rank y.rank with h | h | h
  · rw [add_of_lt h, add_of_gt h]
  · rw [add_of_eq h, add_of_eq h.symm, h, add_comm x.value]
  · rw [add_of_gt h, add_of_lt h]

omit [NonUnitalNonAssocSemiring α] [IsBotZeroClass α] [RankSemiring α] in
/-- Addition is associative. -/
theorem add_assoc' (x y z : Ranked α β) : x + y + z = x + (y + z) := by
  have hr : (x + y + z).rank = (x + (y + z)).rank := by simp only [rank_add, max_assoc]
  rcases lt_trichotomy x.rank y.rank with h | h | h <;>
    rcases lt_trichotomy y.rank z.rank with h' | h' | h'
  · rw [add_of_lt h, add_of_lt h', add_of_lt (h.trans h')]
  · have hz : x.rank < (mk y.rank (y.value + z.value)).rank := h
    rw [add_of_lt h, add_of_eq h', add_of_lt hz]
  · rw [add_of_lt h, add_of_gt h', add_of_lt h]
  · have hxz : x.rank < z.rank := h ▸ h'
    have hz : (mk x.rank (x.value + y.value)).rank < z.rank := hxz
    rw [add_of_eq h, add_of_lt h', add_of_lt hz, add_of_lt hxz]
  · have hl : (mk x.rank (x.value + y.value)).rank = z.rank := h.trans h'
    have hr' : x.rank = (mk y.rank (y.value + z.value)).rank := h
    rw [add_of_eq h, add_of_eq h', add_of_eq hl, add_of_eq hr']
    exact congrArg (mk x.rank) (add_assoc ..)
  · have hzx : z.rank < x.rank := h ▸ h'
    have hz : z.rank < (mk x.rank (x.value + y.value)).rank := hzx
    rw [add_of_eq h, add_of_gt h', add_of_gt hz, add_of_eq h]
  · rw [add_of_gt h, add_of_lt h']
  · have hzx : z.rank < x.rank := h' ▸ h
    have hy : (mk y.rank (y.value + z.value)).rank < x.rank := h
    rw [add_of_gt h, add_of_eq h', add_of_gt hzx, add_of_gt hy]
  · rw [add_of_gt h, add_of_gt h', add_of_gt (h'.trans h), add_of_gt h]

omit [RankSemiring α] in
/-- `0` is a left identity. -/
theorem zero_add' (x : Ranked α β) : 0 + x = x := by
  rcases (IsBotZeroClass.isBot_zero x.rank).lt_or_eq with h | h
  · exact add_of_lt h
  · rw [add_of_eq (show (0 : Ranked α β).rank = x.rank from h)]
    exact ext h (zero_add _)

/-- Multiplication distributes over addition on the left. -/
theorem left_distrib' (x y z : Ranked α β) : x * (y + z) = x * y + x * z := by
  by_cases hx : x.rank = 0
  · have h (w : Ranked α β) : x * w = 0 := mul_of_zero (by rw [hx, zero_mul])
    rw [h, h, h, zero_add']
  rcases lt_trichotomy y.rank z.rank with h | h | h
  · rw [add_of_lt h, add_of_lt]
    simpa only [rank_mul] using RankSemiring.mul_lt_mul_left' h hx
  · have hr : (x * y).rank = (x * z).rank := by rw [rank_mul, rank_mul, h]
    rw [add_of_eq h, add_of_eq hr]
    by_cases h0 : x.rank * y.rank = 0
    · rw [mul_of_zero (y := mk y.rank (y.value + z.value)) h0, mul_of_zero h0, mul_of_zero (h ▸ h0)]
      exact (ext rfl (zero_add _).symm)
    · rw [mul_of_ne (y := mk y.rank (y.value + z.value)) h0, mul_of_ne h0, mul_of_ne (h ▸ h0)]
      exact congrArg (mk _) (mul_add ..)
  · rw [add_of_gt h, add_of_gt]
    simpa only [rank_mul] using RankSemiring.mul_lt_mul_left' h hx

/-- Multiplication distributes over addition on the right. -/
theorem right_distrib' (x y z : Ranked α β) : (x + y) * z = x * z + y * z := by
  by_cases hz : z.rank = 0
  · have h (w : Ranked α β) : w * z = 0 := mul_of_zero (by rw [hz, mul_zero])
    rw [h, h, h, zero_add']
  rcases lt_trichotomy x.rank y.rank with h | h | h
  · rw [add_of_lt h, add_of_lt]
    simpa only [rank_mul] using RankSemiring.mul_lt_mul_right' h hz
  · have hr : (x * z).rank = (y * z).rank := by rw [rank_mul, rank_mul, h]
    rw [add_of_eq h, add_of_eq hr]
    by_cases h0 : x.rank * z.rank = 0
    · rw [mul_of_zero (x := mk x.rank (x.value + y.value)) h0, mul_of_zero h0, mul_of_zero (h ▸ h0)]
      exact (ext rfl (zero_add _).symm)
    · rw [mul_of_ne (x := mk x.rank (x.value + y.value)) h0, mul_of_ne h0, mul_of_ne (h ▸ h0)]
      exact congrArg (mk _) (add_mul ..)
  · rw [add_of_gt h, add_of_gt]
    simpa only [rank_mul] using RankSemiring.mul_lt_mul_right' h hz

instance : NonUnitalNonAssocSemiring (Ranked α β) where
  add := (· + ·)
  zero := 0
  mul := (· * ·)
  nsmul := letI : Zero (Ranked α β) := ⟨mk 0 0⟩; nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_assoc := add_assoc'
  add_comm := add_comm'
  zero_add := zero_add'
  add_zero x := (add_comm' x 0).trans (zero_add' x)
  zero_mul x := mul_of_zero (zero_mul x.rank)
  mul_zero x := mul_of_zero (mul_zero x.rank)
  left_distrib := left_distrib'
  right_distrib := right_distrib'

end Semiring

section Ordered

variable [NonUnitalNonAssocSemiring α] [CompleteLinearOrder α] [IsBotZeroClass α] [RankSemiring α]
variable [NonUnitalNonAssocSemiring β] [CompleteLattice β] [IsBotZeroClass β]
variable [AddLeftMono β] [ExistsAddOfLE β]

omit [NonUnitalNonAssocSemiring α] [IsBotZeroClass α] [RankSemiring α] [AddLeftMono β]
  [ExistsAddOfLE β] [IsBotZeroClass β] [NonUnitalNonAssocSemiring β] in
/-- A pair of better rank is higher. -/
theorem le_of_rank_lt {x y : Ranked α β} (h : x.rank < y.rank) : x ≤ y := le_def.2 (.inl h)

instance : IsBotZeroClass (Ranked α β) :=
  ⟨fun x ↦ le_def.2 <| (IsBotZeroClass.isBot_zero x.rank).lt_or_eq.imp_right fun h ↦
    ⟨h, IsBotZeroClass.isBot_zero x.value⟩⟩

omit [NonUnitalNonAssocSemiring α] [IsBotZeroClass α] [RankSemiring α] [ExistsAddOfLE β] in
/-- Adding never lowers a pair. -/
theorem le_add_right (x y : Ranked α β) : x ≤ x + y := by
  rcases lt_trichotomy x.rank y.rank with h | h | h
  · rw [add_of_lt h]; exact le_of_rank_lt h
  · rw [add_of_eq h]
    refine le_def.2 (.inr ⟨rfl, ?_⟩)
    exact (add_zero x.value).symm.trans_le
      (add_le_add_right (IsBotZeroClass.isBot_zero y.value) _)
  · rw [add_of_gt h]

instance : AddLeftMono (Ranked α β) := ⟨fun c a b h ↦ by
  change c + a ≤ c + b
  rcases le_def.1 h with h | ⟨h, hv⟩
  · rcases lt_trichotomy c.rank b.rank with h' | h' | h'
    · rw [add_of_lt h']
      exact le_of_rank_lt ((rank_add c a).trans_lt (max_lt h' h))
    · rw [add_of_gt (h' ▸ h : a.rank < c.rank), add_of_eq h']
      exact le_def.2 (.inr ⟨rfl, (add_zero c.value).symm.trans_le
        (add_le_add_right (IsBotZeroClass.isBot_zero b.value) _)⟩)
    · rw [add_of_gt h', add_of_gt (h.trans h')]
  · rcases lt_trichotomy c.rank a.rank with h' | h' | h'
    · rw [add_of_lt h', add_of_lt (h ▸ h' : c.rank < b.rank)]
      exact le_def.2 (.inr ⟨h, hv⟩)
    · rw [add_of_eq h', add_of_eq (h'.trans h)]
      exact le_def.2 (.inr ⟨rfl, add_le_add_right hv _⟩)
    · rw [add_of_gt h', add_of_gt (h ▸ h' : b.rank < c.rank)]⟩

omit [NonUnitalNonAssocSemiring α] [IsBotZeroClass α] [RankSemiring α] [AddLeftMono β]
  [IsBotZeroClass β] in
/-- A higher pair is reached by adding to a lower one. -/
theorem exists_add_of_le' {x y : Ranked α β} (h : x ≤ y) : ∃ d, y = x + d := by
  rcases le_def.1 h with h | ⟨h, hv⟩
  · exact ⟨y, (add_of_lt h).symm⟩
  · obtain ⟨e, he⟩ := exists_add_of_le hv
    have hy : y = mk x.rank (x.value + e) := ext h.symm he
    have hSum : x + mk x.rank e = mk x.rank (x.value + e) :=
      add_of_eq (x := x) (y := mk x.rank e) rfl
    exact ⟨mk x.rank e, hy.trans hSum.symm⟩

instance : MulLeftMono (Ranked α β) := ⟨fun c a b h ↦ by
  obtain ⟨d, rfl⟩ := exists_add_of_le' h
  change c * a ≤ c * (a + d)
  rw [mul_add]
  exact le_add_right _ _⟩

instance : MulRightMono (Ranked α β) := ⟨fun c a b h ↦ by
  obtain ⟨d, rfl⟩ := exists_add_of_le' h
  change a * c ≤ (a + d) * c
  rw [add_mul]
  exact le_add_right _ _⟩

end Ordered

end Ranked
