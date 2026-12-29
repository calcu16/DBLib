/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

public import DBLib.LFPL.Basic

/-!
Distributivity of relation operators over one another. An operator `func` distributes over an
operator `op` in argument `n` when applying `op` inside that argument gives the same result as
applying `func` to each of the arguments of `op` and combining the results with `op`. Separate
distributivity asks this of every argument on its own. Joint distributivity applies `op` inside
all arguments at once. When `op` is idempotent, joint distributivity implies separate
distributivity. A join of relations distributes jointly over every join.

Over a complete lattice of values, an operator that distributes over binary joins in an argument
is monotone in that argument. Hence an operator that distributes over binary joins separately in
each argument is monotone.

Key declarations:

* `LFPL.Operator.DistributesAt`
* `LFPL.Operator.DistributesSeparately` and `LFPL.Operator.DistributesJointly`
* `LFPL.Operator.Idempotent`
* `LFPL.Operator.monotone_of_distributesSeparately`
-/

@[expose] public section

namespace LFPL

/-- `func` distributes over `op` in argument `n`, with the other arguments of `func` held fixed. -/
def Operator.DistributesAt (func : Operator N κ α)
    (op : Operator M κ α) (n : Fin N) : Prop :=
  ∀ (Xs : Fin N → Relation κ α) (Ys : Fin M → Relation κ α),
    func (Function.update Xs n (op Ys)) = op (func ∘ (Function.update Xs n ∘ Ys))

/-- `func` distributes over `op` in each of its arguments separately. -/
class Operator.DistributesSeparately (func : Operator N κ α) (op : Operator M κ α) : Prop where
  /-- `func` distributes over `op` in every argument. -/
  distributeSeparately n : func.DistributesAt op n

/-- An application of `op` in argument `n` of `func` can be moved outside `func`. -/
theorem Operator.distributesSeparately {func : Operator N κ α} {op : Operator M κ α} {n : Fin N}
    [h : func.DistributesSeparately op] {Xs : Fin N → Relation κ α} {Ys : Fin M → Relation κ α} :
  func (Function.update Xs n (op Ys)) = op (func ∘ (Function.update Xs n ∘ Ys)) :=
  h.distributeSeparately _ _ _

/-- `func` distributes over `op` in all of its arguments at once. Argument `n` of `func` is `op`
applied to `Xs n`, and each argument of the outer `op` applies `func` to one column of `Xs`. -/
class Operator.DistributesJointly (func : Operator N κ α)
    (op : Operator M κ α) : Prop where
  /-- Applications of `op` in all arguments of `func` can be moved outside `func` together. -/
  distributesJointly (Xs : Fin N → Fin M → Relation κ α) :
     func (op ∘ Xs) = op (func ∘ (flip Xs))

/-- Applications of `op` in all arguments of `func` can be moved outside `func` together. -/
theorem Operator.distributesJointly {func : Operator N κ α} {op : Operator M κ α}
    [h : Operator.DistributesJointly func op] {Xs : Fin N → Fin M → Relation κ α} :
  func (op ∘ Xs) = op (func ∘ (flip Xs)) := h.distributesJointly _

/-- `func` returns `X` whenever its argument `n` is `X`. -/
def Operator.AnnihilatedByAt (func : Operator N κ α) (X : Relation κ α) (n : Fin N) : Prop :=
  func.DistributesAt (Function.const (Fin 0 → _) X) n

/-- `func` returns `X` whenever any one of its arguments is `X`. -/
abbrev Operator.AnnihilatedBy (func : Operator N κ α) (X : Relation κ α) :=
  func.DistributesSeparately (fun  (_ : Fin 0 → _) ↦ X)

/-- `func` returns `X` when every one of its arguments is `X`. -/
class Operator.Idempotent (func : Operator N κ α) : Prop where
  /-- Applying `func` to copies of `X` gives back `X`. -/
  idempotent (X : Relation κ α) : func (fun _ ↦ X) = X

/-- An idempotent operator applied to copies of `X` gives back `X`. -/
theorem Operator.idempotent {func : Operator N κ α} [h : func.Idempotent] {X : Relation κ α} :
  func (fun _ ↦ X) = X := h.idempotent _

/-- The join of at least one relation is idempotent. -/
instance [CompleteLattice α] [NeZero N] :
    Operator.Idempotent (Finset.univ.sup : Operator N κ α) where
  idempotent X := Finset.sup_const Finset.univ_nonempty X

/-- Joins commute, so a join distributes jointly over any join. -/
instance [SemilatticeSup α] [OrderBot α] :
    Operator.DistributesJointly (Finset.univ.sup : Operator N κ α)
      (Finset.univ.sup : Operator M κ α) where
  distributesJointly _ := Finset.sup_comm ..

/-- An operator that distributes jointly over an idempotent `op` also distributes over it
separately in each argument. -/
instance {func : Operator N κ α} {op : Operator M κ α}
    [func.DistributesJointly op] [op.Idempotent] : func.DistributesSeparately op where
  distributeSeparately n Xs Ys :=
    -- Column `n` is `Ys`; every other column `m` holds `M` copies of `Xs m`.
    have hCopies : (op ∘ fun m _ ↦ Xs m) = Xs := funext fun _ ↦ op.idempotent
    have hFlip :
      flip (Function.update (fun m _ ↦ Xs m) n Ys) = Function.update Xs n ∘ Ys :=
      funext₂ fun _ _ ↦ Function.apply_update (fun _ (Zs : Fin M → Relation κ α) ↦ Zs _) ..
    hFlip ▸ Eq.trans
      (hCopies.symm ▸ rfl)
      (Function.comp_update (α := Fin N) .. ▸ func.distributesJointly)

/-- An operator that distributes over joins in argument `n` is monotone in that argument. -/
theorem Operator.DistributesAt.monotoneAt [CompleteLattice α] {func : Operator N κ α} {n : Fin N}
    (h : func.DistributesAt (Finset.univ.sup : BinaryOperator κ α) n) :
    func.MonotoneAt n := fun {Xs Y} hle ↦
  have joined : Finset.univ.sup ![Xs n, Y] = Y := by simpa [Fin.univ_succ] using hle
  have split : func (Function.update Xs n Y) = _ := Eq.trans (joined.symm ▸ rfl) (h Xs ![Xs n, Y])
  split ▸ Finset.le_sup_of_le (Finset.mem_univ 0) (congrArg _ (Function.update_eq_self _ _)).ge

/-- An operator that distributes over joins separately in each argument is monotone. -/
instance Operator.monotone_of_distributesSeparately [CompleteLattice α] (func : Operator N κ α)
    [h : func.DistributesSeparately (Finset.univ.sup : BinaryOperator κ α)] : func.Monotone :=
  Operator.monotoneAtAll fun n ↦ (h.distributeSeparately n).monotoneAt

end LFPL
