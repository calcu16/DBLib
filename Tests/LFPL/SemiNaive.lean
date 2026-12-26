/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

import DBLib.LFPL.SemiNaive
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.FinCases

/-!
A fine-grained delta for a nonlinear Datalog program,

```
R(a, b) :- E(a, b).
R(a, b) :- R(a, i), E(i, j), R(j, b).
```

The delta has one term for each recursive atom and none for the input relation `E`:

```
dR(a, b) :- dR(a, i), E(i, j), R(j, b).
dR(a, b) :- (R ∨ dR)(a, i), E(i, j), dR(j, b).
```

It is proved to be a delta of the program, and semi-naive steps with it are checked on a concrete
graph.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open LFPL

abbrev V := Fin 4
abbrev E := V × V

/-- The path `0 → 1 → 2 → 3`. -/
def graph : Finset E := {(0, 1), (1, 2), (2, 3)}

/-- The pairs joined by a path of odd length, which are those the program derives. -/
def oddPaths : Finset E := {(0, 1), (1, 2), (2, 3), (0, 3)}

/-- The two rules are alternatives. -/
abbrev unionOp : Operator 2 E Bool := Finset.univ.sup

/-- Join on a shared variable, projecting it away. -/
def joinOp : Operator 2 E Bool :=
  fun R p ↦ decide (∃ z, (R 0 (p.1, z) && R 1 (z, p.2)) = true)

instance : joinOp.DistributesSeparately unionOp where
  distributeSeparately n Xs Ys := by
    have hSup (Zs : Fin 2 → Relation E Bool) : unionOp Zs = Zs 0 ⊔ Zs 1 := by
      change Finset.univ.sup Zs = _
      simp [Fin.univ_succ]
    funext p
    rw [hSup, hSup, Bool.eq_iff_iff]
    fin_cases n <;>
      simp [joinOp, and_or_left, or_and_right, exists_or]

/-- A join with an empty relation is empty. -/
theorem joinOp_annihilated (n : Fin 2) : joinOp.AnnihilatedByAt ⊥ n := fun Xs _ ↦ by
  funext p
  fin_cases n <;> simp [joinOp]

/-- The input relation. -/
abbrev edges {Rel : Type} : Formula Rel E Bool := .const fun p ↦ decide (p ∈ graph)

/-- The program. The only variable, `()`, stands for `R`. -/
abbrev program : System Unit E Bool := fun _ ↦
  .binary unionOp edges (.binary joinOp (.binary joinOp (.var ()) edges) (.var ()))

/-- The old value of `R`. -/
abbrev R : Formula (Unit ⊕ Unit) E Bool := .var (.inl ())

/-- The delta of `R`. -/
abbrev dR : Formula (Unit ⊕ Unit) E Bool := .var (.inr ())

/-- The delta program. -/
abbrev delta : Unit → Formula (Unit ⊕ Unit) E Bool := fun _ ↦
  .binary unionOp
    (.binary joinOp (.binary joinOp dR edges) R)
    (.binary joinOp (.binary joinOp (.binary unionOp R dR) edges) dR)

/-- `delta` is a delta of `program`. -/
example : program.IsDelta delta := fun _ ↦ by
  -- Build the delta node by node, then remove the terms that are empty.
  have inner := Formula.isDelta_binary_separately (func := joinOp)
    (Formula.isDelta_var (κ := E) (α := Bool) ())
    (Formula.isDelta_const (Rel := Unit) fun p ↦ decide (p ∈ graph))
  have recursive := Formula.isDelta_binary_separately (func := joinOp) inner
    (Formula.isDelta_var ())
  have whole := Formula.isDelta_binary_jointly (func := unionOp)
    (Formula.isDelta_const (Rel := Unit) fun p ↦ decide (p ∈ graph)) recursive
  refine whole.congr fun env ↦ ?_
  have eval_binary (f : Operator 2 E Bool) (φ ψ : Formula (Unit ⊕ Unit) E Bool) :
      (Formula.binary f φ ψ).eval env = f ![φ.eval env, ψ.eval env] :=
    congrArg f <| funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hSup (X Y : Relation E Bool) : unionOp ![X, Y] = X ⊔ Y := by
    change Finset.univ.sup ![X, Y] = _
    simp [Fin.univ_succ]
  have emptyRight (X : Relation E Bool) : joinOp ![X, ⊥] = ⊥ :=
    (joinOp_annihilated 1).apply_eq rfl
  have hBot : (Formula.const ⊥ : Formula (Unit ⊕ Unit) E Bool).eval env = ⊥ := rfl
  have hNew : (Formula.binary joinOp (.var ()) edges).toNew.eval env =
      joinOp ![env (.inl ()) ⊔ env (.inr ()), fun p ↦ decide (p ∈ graph)] :=
    congrArg joinOp <| funext <| Fin.forall_fin_two.2 ⟨hSup _ _, rfl⟩
  have hOld : (edges : Formula Unit E Bool).toOld.eval env = fun p ↦ decide (p ∈ graph) := rfl
  have hOldR : (Formula.var () : Formula Unit E Bool).toOld.eval env = env (.inl ()) := rfl
  simp only [eval_binary, hBot, hNew, hOld, hOldR, hSup, emptyRight, bot_sup_eq, sup_bot_eq]
  rfl

/-- One semi-naive step, keeping only the facts not yet known. -/
def step (s : Environment Unit E Bool × Environment Unit E Bool) :
    Environment Unit E Bool × Environment Unit E Bool :=
  (s.1 ⊔ s.2, (fun X ↦ (delta X).eval (Sum.elim s.1 s.2)) \ (s.1 ⊔ s.2))

/-- The base facts, which are the value of the program when `R` is empty. -/
def base : Environment Unit E Bool := fun _ p ↦ decide (p ∈ graph)

/-- The starting delta is the base facts. -/
example : program.ico ⊥ = base := by decide

/-- The first step derives the one path of length three. -/
example : step (⊥, base) = (base, fun _ p ↦ decide (p = (0, 3))) := by decide

/-- The second step finds nothing new. -/
example : step (base, fun _ p ↦ decide (p = (0, 3))) =
    (fun _ p ↦ decide (p ∈ oddPaths), ⊥) := by decide
