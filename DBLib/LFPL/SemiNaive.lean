/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

public import DBLib.LFPL.Basic
public import Mathlib.Algebra.Order.IsBotOne

/-!
Semi-naive evaluation of a system. A delta reads each variable twice: its previously known value,
written `↑X`, and what was added since, written `Δ X`. The two are merged by `+`, which need not be
idempotent, so that values such as path counts are supported.

A delta of a system is a system over both copies of the variables, and a semi-naive step is one
application of its `ico`. Starting from `0` with the delta `ico Φ 0`, the old side after `n` steps
is the `n`th naive iterate of `Φ`. This needs no monotonicity. If `Φ` is monotone and `0` is the
least value, then a step that leaves the old side unchanged has reached the least fixed point.

Key declarations:

* `LFPL.DeltaRel`
* `LFPL.DeltaRel.Δ`
* `LFPL.Environment.old`, `LFPL.Environment.delta` and `LFPL.Environment.withDelta`
* `LFPL.System.IsDelta`
* `LFPL.System.IsDelta.iterate_old` and `LFPL.System.IsDelta.iterate_old_add_delta`
* `LFPL.System.IsDelta.iterate_old_eq_lfp`
-/

@[expose] public section

namespace LFPL

/-- The relation variables of a delta: an old side and a delta side for each variable in `Rel`. -/
abbrev DeltaRel (Rel : Type _) : Type _ := Rel ⊕ Rel

namespace DeltaRel

/-- The old side of a variable, holding its previously known value without the delta. This lets
`↑X` be written where a `DeltaRel` is expected. -/
scoped instance {Rel : Type _} : Coe Rel (DeltaRel Rel) := ⟨Sum.inl⟩

/-- The delta side of a variable. -/
abbrev Δ {Rel : Type _} (X : Rel) : DeltaRel Rel := Sum.inr X

end DeltaRel

variable {Rel : Type _} {κ : Type _} {α : Type _}

/-- The old side of an environment: the values read by each `↑X`. -/
abbrev Environment.old (env : Environment (DeltaRel Rel) κ α) : Environment Rel κ α :=
  fun X ↦ env (.inl X)

/-- The delta side of an environment: the values read by each `Δ X`. -/
abbrev Environment.delta (env : Environment (DeltaRel Rel) κ α) : Environment Rel κ α :=
  fun X ↦ env (.inr X)

/-- The environment for a delta: `↑X` reads `e X`, and `Δ X` reads `d X`. -/
abbrev Environment.withDelta (e d : Environment Rel κ α) : Environment (DeltaRel Rel) κ α :=
  Sum.elim e d

/-- `Ψ` is a delta of the system `Φ` if one step of `Ψ` moves the delta into the old side, and
leaves on the delta side what `ico Φ` gains from it. -/
def System.IsDelta [AddCommMonoid α] (Φ : System Rel κ α) (Ψ : System (DeltaRel Rel) κ α) :
    Prop :=
  ∀ env : Environment (DeltaRel Rel) κ α,
    (Ψ.ico env).old = env.old + env.delta ∧
      Φ.ico (env.old + env.delta) = Φ.ico env.old + (Ψ.ico env).delta

namespace System.IsDelta

variable [AddCommMonoid α] {Φ : System Rel κ α} {Ψ : System (DeltaRel Rel) κ α}

/-- A step of the delta preserves that the delta side is what `ico Φ` gains over the old side. -/
private theorem ico_old_step (h : Φ.IsDelta Ψ) {env : Environment (DeltaRel Rel) κ α}
    (hEnv : Φ.ico env.old = env.old + env.delta) :
    Φ.ico (Ψ.ico env).old = (Ψ.ico env).old + (Ψ.ico env).delta :=
  (congrArg Φ.ico (h env).1).trans <| (h env).2.trans <|
    congrArg (· + (Ψ.ico env).delta) (hEnv.trans (h env).1.symm)

/-- Every semi-naive iterate has on its delta side what `ico Φ` gains over its old side. -/
private theorem ico_old_iterate (h : Φ.IsDelta Ψ) :
    (n : ℕ) →
      let env := Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))
      Φ.ico env.old = env.old + env.delta
| 0 => (zero_add _).symm
| n + 1 =>
  Function.iterate_succ_apply' Ψ.ico n _ ▸ h.ico_old_step (ico_old_iterate h n)

/-- After `n` semi-naive steps the old side is the `n`th naive iterate. -/
theorem iterate_old (h : Φ.IsDelta Ψ) :
    (n : ℕ) → (Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))).old = Φ.ico^[n] 0
| 0 => rfl
| n + 1 =>
  Function.iterate_succ_apply' Ψ.ico n _ ▸
  Function.iterate_succ_apply' Φ.ico n _ ▸
  (h _).1.trans ((h.ico_old_iterate n).symm.trans (congrArg Φ.ico (iterate_old h n)))

/-- After `n` semi-naive steps the two sides together are the next naive iterate. -/
theorem iterate_old_add_delta (h : Φ.IsDelta Ψ) (n : ℕ) :
    let env := Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))
    env.old + env.delta = Φ.ico^[n + 1] 0 :=
  (h.ico_old_iterate n).symm.trans <|
    (congrArg Φ.ico (h.iterate_old n)).trans (Function.iterate_succ_apply' Φ.ico n _).symm

/-- Semi-naive evaluation may stop when a step leaves the old side unchanged: it is then the least
fixed point of `Φ`. -/
theorem iterate_old_eq_lfp [CompleteLattice α] [IsBotZeroClass α] [Φ.Monotone] (h : Φ.IsDelta Ψ)
    {n : ℕ}
    (hStable : (Ψ.ico^[n + 1] (Environment.withDelta 0 (Φ.ico 0))).old =
      (Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))).old) :
    (Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))).old = Φ.lfp :=
  have hZero : (0 : Environment Rel κ α) = ⊥ :=
    le_antisymm (fun _ _ ↦ IsBotZeroClass.isBot_zero _) bot_le
  have hLe : (Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))).old ≤ Φ.lfp :=
    (h.iterate_old n).trans_le (hZero ▸ Φ.iterate_ico_le_lfp n)
  have hFixed : Φ.ico (Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))).old =
      (Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))).old :=
    (congrArg Φ.ico (h.iterate_old n)).trans <|
      (Function.iterate_succ_apply' Φ.ico n _).symm.trans <|
        (h.iterate_old (n + 1)).symm.trans hStable
  le_antisymm hLe (OrderHom.lfp_le_fixed ⟨Φ.ico, Φ.monotone⟩ hFixed)

end System.IsDelta

end LFPL
