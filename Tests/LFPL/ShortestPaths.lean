/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

import DBLib.LFPL.SemiNaive
import Tests.LFPL.LexSemiring
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Ring.Synonym
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Algebra.Tropical.Lattice
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.CompleteLattice.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
Shortest distances and counts of shortest paths, as systems over a semiring, with their semi-naive
evaluation.

```
D(x, y) :- edge(x, y) ; D(x, z), D(z, y).        -- shortest distance
P(x, y) :- edge(x, y) ; P(x, z), edge(z, y).     -- shortest paths and their number
```

One join, `∑ z, R(x, z) * S(z, y)`, serves both. Over the tropical semiring it takes the minimum
of the summed lengths. Over `ShortestPaths`, pairs of a length and a
count built by `Ranked`, it also adds up the number of paths attaining it.
Counting uses the linear rule, since the nonlinear one splits a path in several ways and would
count it once for each.

Both value types are ordered so that `0`, meaning no path, is the least value: shorter paths are
higher, and so are more paths of the same length. The delta of each program is built with
`Formula.Delta`, and every semi-naive step is checked on a graph with a cycle and two shortest
paths from `0` to `3`. The last old side is then the least fixed point. With the delta pruned, it
also becomes empty despite the cycle.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open LFPL LFPL.DeltaRel

abbrev V := Fin 4
abbrev E := V × V

section Join

variable {α : Type} [NonUnitalNonAssocSemiring α]

/-- Join on the shared variable `z`, summing over its values. -/
def joinOp : BinaryOperator E α :=
  .ofFun fun R S p ↦ ∑ z, R (p.1, z) * S (z, p.2)

instance : (joinOp : BinaryOperator E α).DistributesSeparately Operator.add where
  distributeSeparately n Xs Ys := by
    funext p
    fin_cases n <;>
      simp [joinOp, BinaryOperator.ofFun, Operator.add, add_mul, mul_add, Finset.sum_add_distrib]

/-- A join with an empty relation is empty. -/
theorem joinOp_annihilated : (joinOp : BinaryOperator E α).AnnihilatedBy 0 :=
  ⟨fun n Xs _ ↦ by
    funext p
    fin_cases n <;> simp [joinOp, BinaryOperator.ofFun]⟩

section Monotone

variable [PartialOrder α] [AddLeftMono α] [MulLeftMono α] [MulRightMono α]

instance : (joinOp : BinaryOperator E α).Monotone :=
  ⟨fun a b h p ↦
    show (∑ z, a 0 (p.1, z) * a 1 (z, p.2)) ≤ ∑ z, b 0 (p.1, z) * b 1 (z, p.2) from
      Finset.sum_le_sum fun _ _ ↦ mul_le_mul' (h 0 _) (h 1 _)⟩

instance : (Operator.add : BinaryOperator E α).Monotone :=
  ⟨fun _ _ h p ↦ add_le_add (h 0 p) (h 1 p)⟩

end Monotone

/-- The nonlinear program, joining paths with paths. -/
abbrev nonlinear (edges : Relation E α) : System Unit E α :=
  fun _ ↦ .const edges + .binary joinOp (.var ()) (.var ())

/-- The arguments of the recursive join of `nonlinear`, and their deltas. -/
abbrev nonlinearArgs : Fin 2 → Formula Unit E α := ![.var (), .var ()]

/-- The delta of each argument of the nonlinear join. -/
abbrev nonlinearArgDeltas : Fin 2 → Formula (DeltaRel Unit) E α :=
  ![.var (Δ ()), .var (Δ ())]

/-- One term for each recursive atom of the nonlinear program. -/
abbrev nonlinearDelta : System (DeltaRel Unit) E α :=
  System.ofDeltas fun _ ↦ .const 0 +
    .sum ((List.finRange 2).map (Formula.deltaTerm joinOp nonlinearArgs nonlinearArgDeltas))

theorem nonlinear_delta (edges : Relation E α) : (nonlinear edges).Delta nonlinearDelta :=
  .ofDeltas fun _ ↦
    .add (.const _) (.separately (Fin.forall_fin_two.2 ⟨.var (), .var ()⟩))

/-- The linear program, extending paths by one edge. -/
abbrev linear (edges : Relation E α) : System Unit E α :=
  fun _ ↦ .const edges + .binary joinOp (.var ()) (.const edges)

section Monotone

variable [PartialOrder α] [AddLeftMono α] [MulLeftMono α] [MulRightMono α]

instance (edges : Relation E α) : (nonlinear edges).Monotone :=
  have (X : Unit) : Formula.Monotone (nonlinear edges X) :=
    show Formula.Monotone (Formula.binary Operator.add (.const edges)
      (.binary joinOp (.var ()) (.var ()))) from inferInstance
  inferInstance

instance (edges : Relation E α) : (linear edges).Monotone :=
  have (X : Unit) : Formula.Monotone (linear edges X) :=
    show Formula.Monotone (Formula.binary Operator.add (.const edges)
      (.binary joinOp (.var ()) (.const edges))) from inferInstance
  inferInstance

end Monotone

/-- The arguments of the recursive join of `linear`. -/
abbrev linearArgs (edges : Relation E α) : Fin 2 → Formula Unit E α :=
  ![.var (), .const edges]

/-- The delta of each argument of the linear join. The edges gain nothing. -/
abbrev linearArgDeltas : Fin 2 → Formula (DeltaRel Unit) E α :=
  ![.var (Δ ()), .const 0]

/-- Only the recursive atom has a term. -/
abbrev linearDelta (edges : Relation E α) : System (DeltaRel Unit) E α :=
  System.ofDeltas fun _ ↦ .const 0 +
    .sum ([0].map (Formula.deltaTerm joinOp (linearArgs edges) linearArgDeltas))

theorem linear_delta (edges : Relation E α) : (linear edges).Delta (linearDelta edges) :=
  .ofDeltas fun _ ↦
    .add (.const _) (.annihilated joinOp_annihilated
      (Fin.forall_fin_two.2 ⟨.var (), .const _⟩) [0] (List.nodup_singleton _)
      (Fin.forall_fin_two.2 ⟨fun h ↦ (h List.mem_cons_self).elim, fun _ _ ↦ rfl⟩))

end Join

/-- The values of an environment holding an old and a delta relation. -/
abbrev State (α : Type) := Environment (DeltaRel Unit) E α

/-- The state with the given old and delta relations. -/
abbrev state {α : Type} (old delta : Relation E α) : State α :=
  Environment.withDelta (fun _ ↦ old) fun _ ↦ delta

/-- The relation holding the listed values, and `0` elsewhere. -/
def table {α : Type} [Zero α] (facts : List (E × α)) : Relation E α :=
  fun p ↦ (facts.lookup p).getD 0

/-! ### Shortest distance -/

section Distance

/-- Lengths, where `+` is the minimum, `*` adds, and `0` is unreachable. The order is reversed, so
that `0` is least. -/
abbrev Dist := (MinTropical ℕ∞)ᵒᵈ

/-- The complete lattice of tropical lengths, carried over from the lengths. -/
noncomputable instance : CompleteLinearOrder (MinTropical ℕ∞) :=
  letI suprema : CompleteLattice (MinTropical ℕ∞) :=
    MinTropical.tropOrderIso.toGaloisInsertion.liftCompleteLattice
  letI : BoundedOrder (MinTropical ℕ∞) := suprema.toBoundedOrder
  { (inferInstance : LinearOrder (MinTropical ℕ∞)),
    LinearOrder.toBiheytingAlgebra (MinTropical ℕ∞), suprema with }

instance : IsBotZeroClass Dist :=
  ⟨fun a ↦ show MinTropical.untrop (OrderDual.ofDual a) ≤ ⊤ from le_top⟩

/-- The length `n`. -/
def dist (n : ℕ) : Dist := OrderDual.toDual (MinTropical.trop (n : ℕ∞))

instance : RankSemiring Dist where
  add_eq_max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact MinTropical.add_eq_right h
    · rw [max_eq_left h]; exact MinTropical.add_eq_left h
  mul_lt_mul_right' h hc :=
    WithTop.add_lt_add_right (fun e ↦ hc (MinTropical.untrop_injective e)) h
  mul_lt_mul_left' h hc :=
    WithTop.add_lt_add_left (fun e ↦ hc (MinTropical.untrop_injective e)) h

/-- Weighted edges: a cycle through `3 → 0`, and a long shortcut from `0` to `3`. -/
def weights : Relation E Dist :=
  table [((0, 1), dist 1), ((0, 2), dist 1), ((0, 3), dist 5), ((1, 3), dist 1),
    ((2, 3), dist 1), ((3, 0), dist 1)]

/-- The state after 0 steps. -/
def distance0 : State Dist :=
  state (table [])
    (table [
      ((0, 1), dist 1), ((0, 2), dist 1), ((0, 3), dist 5), ((1, 3), dist 1), ((2, 3), dist 1),
      ((3, 0), dist 1)])

/-- The state after 1 steps. -/
def distance1 : State Dist :=
  state (table [
      ((0, 1), dist 1), ((0, 2), dist 1), ((0, 3), dist 5), ((1, 3), dist 1), ((2, 3), dist 1),
      ((3, 0), dist 1)])
    (table [
      ((0, 0), dist 6), ((0, 3), dist 2), ((1, 0), dist 2), ((2, 0), dist 2), ((3, 1), dist 2),
      ((3, 2), dist 2), ((3, 3), dist 6)])

/-- The state after 2 steps. -/
def distance2 : State Dist :=
  state (table [
      ((0, 0), dist 6), ((0, 1), dist 1), ((0, 2), dist 1), ((0, 3), dist 2), ((1, 0), dist 2),
      ((1, 3), dist 1), ((2, 0), dist 2), ((2, 3), dist 1), ((3, 0), dist 1), ((3, 1), dist 2),
      ((3, 2), dist 2), ((3, 3), dist 6)])
    (table [
      ((0, 0), dist 3), ((0, 1), dist 4), ((0, 2), dist 4), ((0, 3), dist 8), ((1, 0), dist 8),
      ((1, 1), dist 3), ((1, 2), dist 3), ((1, 3), dist 4), ((2, 0), dist 8), ((2, 1), dist 3),
      ((2, 2), dist 3), ((2, 3), dist 4), ((3, 0), dist 4), ((3, 1), dist 8), ((3, 2), dist 8),
      ((3, 3), dist 3)])

/-- The state after 3 steps. -/
def distance3 : State Dist :=
  state (table [
      ((0, 0), dist 3), ((0, 1), dist 1), ((0, 2), dist 1), ((0, 3), dist 2), ((1, 0), dist 2),
      ((1, 1), dist 3), ((1, 2), dist 3), ((1, 3), dist 1), ((2, 0), dist 2), ((2, 1), dist 3),
      ((2, 2), dist 3), ((2, 3), dist 1), ((3, 0), dist 1), ((3, 1), dist 2), ((3, 2), dist 2),
      ((3, 3), dist 3)])
    (table [
      ((0, 0), dist 6), ((0, 1), dist 4), ((0, 2), dist 4), ((0, 3), dist 5), ((1, 0), dist 5),
      ((1, 1), dist 6), ((1, 2), dist 6), ((1, 3), dist 4), ((2, 0), dist 5), ((2, 1), dist 6),
      ((2, 2), dist 6), ((2, 3), dist 4), ((3, 0), dist 4), ((3, 1), dist 5), ((3, 2), dist 5),
      ((3, 3), dist 6)])

/-- The first delta is one naive step from nothing. -/
example : Environment.withDelta 0 ((nonlinear weights).ico 0) = distance0 := by decide

theorem distance_step1 : nonlinearDelta.ico distance0 = distance1 := by decide

theorem distance_step2 : nonlinearDelta.ico distance1 = distance2 := by decide

theorem distance_step3 : nonlinearDelta.ico distance2 = distance3 := by decide

/-- After three semi-naive steps the old side is the least fixed point. -/
example : (nonlinear weights).lfp = ↑distance3 :=
  have hStart : Environment.withDelta 0 ((nonlinear weights).ico 0) = distance0 := by decide
  have hSteps : nonlinearDelta.ico^[3] distance0 = distance3 :=
    show nonlinearDelta.ico (nonlinearDelta.ico
        (nonlinearDelta.ico distance0)) = distance3 by
      rw [distance_step1, distance_step2, distance_step3]
  have hState : nonlinearDelta.ico^[3]
      (Environment.withDelta 0 ((nonlinear weights).ico 0)) = distance3 :=
    (congrArg _ hStart).trans hSteps
  have hStable : (nonlinearDelta.ico distance3 : Environment Unit E Dist) =
      ↑distance3 := by decide
  have h := (nonlinear_delta weights).isDelta.isStep.iterate_old_eq_lfp (n := 3) <| by
    rw [Function.iterate_succ_apply', hState, hStable]
  (hState ▸ h).symm

/-! With pruning, only entries that change the old side stay in the delta. -/

/-- The state after 1 pruned steps. -/
def distancePruned1 : State Dist :=
  state (table [
      ((0, 1), dist 1), ((0, 2), dist 1), ((0, 3), dist 5), ((1, 3), dist 1), ((2, 3), dist 1),
      ((3, 0), dist 1)])
    (table [
      ((0, 0), dist 6), ((0, 3), dist 2), ((1, 0), dist 2), ((2, 0), dist 2), ((3, 1), dist 2),
      ((3, 2), dist 2), ((3, 3), dist 6)])

/-- The state after 2 pruned steps. -/
def distancePruned2 : State Dist :=
  state (table [
      ((0, 0), dist 6), ((0, 1), dist 1), ((0, 2), dist 1), ((0, 3), dist 2), ((1, 0), dist 2),
      ((1, 3), dist 1), ((2, 0), dist 2), ((2, 3), dist 1), ((3, 0), dist 1), ((3, 1), dist 2),
      ((3, 2), dist 2), ((3, 3), dist 6)])
    (table [
      ((0, 0), dist 3), ((1, 1), dist 3), ((1, 2), dist 3), ((2, 1), dist 3), ((2, 2), dist 3),
      ((3, 3), dist 3)])

/-- The state after 3 pruned steps. -/
def distancePruned3 : State Dist :=
  state (table [
      ((0, 0), dist 3), ((0, 1), dist 1), ((0, 2), dist 1), ((0, 3), dist 2), ((1, 0), dist 2),
      ((1, 1), dist 3), ((1, 2), dist 3), ((1, 3), dist 1), ((2, 0), dist 2), ((2, 1), dist 3),
      ((2, 2), dist 3), ((2, 3), dist 1), ((3, 0), dist 1), ((3, 1), dist 2), ((3, 2), dist 2),
      ((3, 3), dist 3)])
    (table [])

theorem distance_pruned_step1 :
    (nonlinearDelta.prune Operator.novel).ico distance0 = distancePruned1 := by decide

theorem distance_pruned_step2 :
    (nonlinearDelta.prune Operator.novel).ico distancePruned1 = distancePruned2 := by decide

theorem distance_pruned_step3 :
    (nonlinearDelta.prune Operator.novel).ico distancePruned2 = distancePruned3 := by decide

/-- Pruning empties the delta after 3 steps, and the old side is the least fixed point. -/
example : (nonlinear weights).lfp = ↑distancePruned3 :=
  have hState : (nonlinearDelta.prune Operator.novel).ico^[3]
      (Environment.withDelta 0 ((nonlinear weights).ico 0)) = distancePruned3 := by
    rw [show Environment.withDelta 0 ((nonlinear weights).ico 0) = distance0 by decide]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, 
      distance_pruned_step1, distance_pruned_step2, distance_pruned_step3]
  have hEmpty : Δ distancePruned3 = 0 := by decide
  have hStep := (nonlinear_delta weights).isDelta.isStep.prune Operator.add_novel
  have h := hStep.iterate_old_eq_lfp_of_delta (n := 3) <| by
    rw [hState, hEmpty]
  (hState ▸ h).symm

end Distance

/-! ### Number of shortest paths -/

/-- The length of the shortest paths and how many there are. The shorter paths are kept, and the
counts add up on a tie. -/
abbrev ShortestPaths := Ranked Dist ℕ∞

/-- Found ahead of time, which keeps the searches for equality of whole states short. -/
instance : DecidableEq ShortestPaths := inferInstance

section Count

/-- `n` shortest paths of length `d`. -/
def paths (d n : ℕ) : ShortestPaths := .mk (dist d) n

/-- The same edges as `weights`, each being one path. -/
def edgePaths : Relation E ShortestPaths :=
  table [((0, 1), paths 1 1), ((0, 2), paths 1 1), ((0, 3), paths 5 1), ((1, 3), paths 1 1),
    ((2, 3), paths 1 1), ((3, 0), paths 1 1)]

/-- The state after 0 steps. -/
def count0 : State ShortestPaths :=
  state (table [])
    (table [
      ((0, 1), paths 1 1), ((0, 2), paths 1 1), ((0, 3), paths 5 1), ((1, 3), paths 1 1),
      ((2, 3), paths 1 1), ((3, 0), paths 1 1)])

/-- The state after 1 steps. -/
def count1 : State ShortestPaths :=
  state (table [
      ((0, 1), paths 1 1), ((0, 2), paths 1 1), ((0, 3), paths 5 1), ((1, 3), paths 1 1),
      ((2, 3), paths 1 1), ((3, 0), paths 1 1)])
    (table [
      ((0, 0), paths 6 1), ((0, 3), paths 2 2), ((1, 0), paths 2 1), ((2, 0), paths 2 1),
      ((3, 1), paths 2 1), ((3, 2), paths 2 1), ((3, 3), paths 6 1)])

/-- The state after 2 steps. -/
def count2 : State ShortestPaths :=
  state (table [
      ((0, 0), paths 6 1), ((0, 1), paths 1 1), ((0, 2), paths 1 1), ((0, 3), paths 2 2),
      ((1, 0), paths 2 1), ((1, 3), paths 1 1), ((2, 0), paths 2 1), ((2, 3), paths 1 1),
      ((3, 0), paths 1 1), ((3, 1), paths 2 1), ((3, 2), paths 2 1), ((3, 3), paths 6 1)])
    (table [
      ((0, 0), paths 3 2), ((0, 1), paths 7 1), ((0, 2), paths 7 1), ((0, 3), paths 11 1),
      ((1, 1), paths 3 1), ((1, 2), paths 3 1), ((1, 3), paths 7 1), ((2, 1), paths 3 1),
      ((2, 2), paths 3 1), ((2, 3), paths 7 1), ((3, 0), paths 7 1), ((3, 3), paths 3 2)])

/-- The state after 3 steps. -/
def count3 : State ShortestPaths :=
  state (table [
      ((0, 0), paths 3 2), ((0, 1), paths 1 1), ((0, 2), paths 1 1), ((0, 3), paths 2 2),
      ((1, 0), paths 2 1), ((1, 1), paths 3 1), ((1, 2), paths 3 1), ((1, 3), paths 1 1),
      ((2, 0), paths 2 1), ((2, 1), paths 3 1), ((2, 2), paths 3 1), ((2, 3), paths 1 1),
      ((3, 0), paths 1 1), ((3, 1), paths 2 1), ((3, 2), paths 2 1), ((3, 3), paths 3 2)])
    (table [
      ((0, 0), paths 12 1), ((0, 1), paths 4 2), ((0, 2), paths 4 2), ((0, 3), paths 8 4),
      ((1, 0), paths 8 1), ((1, 3), paths 4 2), ((2, 0), paths 8 1), ((2, 3), paths 4 2),
      ((3, 0), paths 4 2), ((3, 1), paths 8 1), ((3, 2), paths 8 1), ((3, 3), paths 12 1)])

/-- The first delta is one naive step from nothing. -/
example : Environment.withDelta 0 ((linear edgePaths).ico 0) = count0 := by decide

theorem count_step1 : (linearDelta edgePaths).ico count0 = count1 := by decide

theorem count_step2 : (linearDelta edgePaths).ico count1 = count2 := by decide

theorem count_step3 : (linearDelta edgePaths).ico count2 = count3 := by decide

/-- After three semi-naive steps the old side is the least fixed point. -/
example : (linear edgePaths).lfp = ↑count3 :=
  have hStart : Environment.withDelta 0 ((linear edgePaths).ico 0) = count0 := by decide
  have hSteps : (linearDelta edgePaths).ico^[3] count0 = count3 :=
    show (linearDelta edgePaths).ico ((linearDelta edgePaths).ico
        ((linearDelta edgePaths).ico count0)) = count3 by
      rw [count_step1, count_step2, count_step3]
  have hState : (linearDelta edgePaths).ico^[3]
      (Environment.withDelta 0 ((linear edgePaths).ico 0)) = count3 :=
    (congrArg _ hStart).trans hSteps
  have hStable : ((linearDelta edgePaths).ico count3 : Environment Unit E ShortestPaths) =
      ↑count3 := by decide
  have h := (linear_delta edgePaths).isDelta.isStep.iterate_old_eq_lfp (n := 3) <| by
    rw [Function.iterate_succ_apply', hState, hStable]
  (hState ▸ h).symm

/-! With pruning. -/

/-- The state after 1 pruned steps. -/
def countPruned1 : State ShortestPaths :=
  state (table [
      ((0, 1), paths 1 1), ((0, 2), paths 1 1), ((0, 3), paths 5 1), ((1, 3), paths 1 1),
      ((2, 3), paths 1 1), ((3, 0), paths 1 1)])
    (table [
      ((0, 0), paths 6 1), ((0, 3), paths 2 2), ((1, 0), paths 2 1), ((2, 0), paths 2 1),
      ((3, 1), paths 2 1), ((3, 2), paths 2 1), ((3, 3), paths 6 1)])

/-- The state after 2 pruned steps. -/
def countPruned2 : State ShortestPaths :=
  state (table [
      ((0, 0), paths 6 1), ((0, 1), paths 1 1), ((0, 2), paths 1 1), ((0, 3), paths 2 2),
      ((1, 0), paths 2 1), ((1, 3), paths 1 1), ((2, 0), paths 2 1), ((2, 3), paths 1 1),
      ((3, 0), paths 1 1), ((3, 1), paths 2 1), ((3, 2), paths 2 1), ((3, 3), paths 6 1)])
    (table [
      ((0, 0), paths 3 2), ((1, 1), paths 3 1), ((1, 2), paths 3 1), ((2, 1), paths 3 1),
      ((2, 2), paths 3 1), ((3, 3), paths 3 2)])

/-- The state after 3 pruned steps. -/
def countPruned3 : State ShortestPaths :=
  state (table [
      ((0, 0), paths 3 2), ((0, 1), paths 1 1), ((0, 2), paths 1 1), ((0, 3), paths 2 2),
      ((1, 0), paths 2 1), ((1, 1), paths 3 1), ((1, 2), paths 3 1), ((1, 3), paths 1 1),
      ((2, 0), paths 2 1), ((2, 1), paths 3 1), ((2, 2), paths 3 1), ((2, 3), paths 1 1),
      ((3, 0), paths 1 1), ((3, 1), paths 2 1), ((3, 2), paths 2 1), ((3, 3), paths 3 2)])
    (table [])

theorem count_pruned_step1 :
    ((linearDelta edgePaths).prune Operator.novel).ico count0 = countPruned1 := by decide

theorem count_pruned_step2 :
    ((linearDelta edgePaths).prune Operator.novel).ico countPruned1 = countPruned2 := by decide

theorem count_pruned_step3 :
    ((linearDelta edgePaths).prune Operator.novel).ico countPruned2 = countPruned3 := by decide

/-- Pruning empties the delta after 3 steps, and the old side is the least fixed point. -/
example : (linear edgePaths).lfp = ↑countPruned3 :=
  have hState : ((linearDelta edgePaths).prune Operator.novel).ico^[3]
      (Environment.withDelta 0 ((linear edgePaths).ico 0)) = countPruned3 := by
    rw [show Environment.withDelta 0 ((linear edgePaths).ico 0) = count0 by decide]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, 
      count_pruned_step1, count_pruned_step2, count_pruned_step3]
  have hEmpty : Δ countPruned3 = 0 := by decide
  have hStep := (linear_delta edgePaths).isDelta.isStep.prune Operator.add_novel
  have h := hStep.iterate_old_eq_lfp_of_delta (n := 3) <| by
    rw [hState, hEmpty]
  (hState ▸ h).symm

end Count
