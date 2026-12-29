/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

public import DBLib.LFPL.Distributivity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.IsBotOne
public import Mathlib.Order.Heyting.Basic

/-!
Semi-naive evaluation of a system. A delta reads each variable twice: its previously known value,
written `↑X`, and what was added since, written `Δ X`. The two are merged by `+`, which need not be
idempotent, so that values such as path counts are supported.

A delta of a system is a system over both copies of the variables, and a semi-naive step is one
application of its `ico`. Starting from `0` with the delta `ico Φ 0`, the old side after `n` steps
is the `n`th naive iterate of `Φ`. The loop only relies on `IsStep`: a step preserves that the
two sides sum to `ico Φ` of the old side. So the delta side may be pruned of entries that
would not change the old side. Pruning takes any operator `sub` with `o + sub d o = o + d`. The
operator `novel` satisfies this for all values, by keeping the entries that would change the old
side. When `+` is the join, so does `monus`, which may keep less than `novel` if the values are not
totally ordered. None of this needs monotonicity. If `Φ` is monotone and `0` is the
least value, then the old side is the least fixed point once a step leaves it unchanged, or once
the delta side is empty.

The inductive relation `Formula.Delta` builds a delta of a formula node by node, and
`System.Delta` assembles the delta of a system from those of its formulas. Every delta built this
way satisfies the semantic specification `IsDelta`, which the loop theorems use. A variable
gains its delta side and a constant gains nothing. An operator that distributes over `+` jointly in
its arguments is applied to the deltas of its arguments. An operator that distributes over `+` in
each argument separately, such as a join, gives one term for each argument. If `0` also annihilates
it, the terms of the arguments that gain nothing may be omitted. Any formula
with the same value may be substituted for a delta.

Key declarations:

* `LFPL.DeltaRel`
* `LFPL.HasDelta` and `LFPL.DeltaRel.elim`
* `LFPL.Environment.old` and `LFPL.Environment.withDelta`
* `LFPL.System.IsDelta`
* `LFPL.System.IsStep`, `LFPL.System.IsStep.invariant`, `LFPL.System.IsDelta.isStep` and
  `LFPL.System.IsStep.prune`
* `LFPL.Operator.novel` and `LFPL.Operator.monus`
* `LFPL.System.IsStep.iterate_old` and `LFPL.System.IsStep.iterate_old_add_delta`
* `LFPL.System.IsStep.iterate_old_eq_lfp` and `LFPL.System.IsStep.iterate_old_eq_lfp_of_delta`
* `LFPL.Formula.IsDelta`, `LFPL.Formula.Delta` and `LFPL.Formula.Delta.isDelta`
* `LFPL.System.ofDeltas`, `LFPL.System.Delta` and `LFPL.System.Delta.isDelta`
-/

@[expose] public section

namespace LFPL

/-- The relation variables of a delta: an old side and a delta side for each variable in `Rel`. -/
abbrev DeltaRel (Rel : Type _) : Type _ := Rel ⊕ Rel

namespace DeltaRel

/-- The old side of a variable, holding its previously known value without the delta. This lets
`↑X` be written where a `DeltaRel` is expected. -/
scoped instance {Rel : Type _} : Coe Rel (DeltaRel Rel) := ⟨Sum.inl⟩

/-- Define something on each side of the delta variables: `old X` at `↑X`, and `delta X` at
`Δ X`. -/
abbrev elim {Rel : Type _} {β : Sort _} (old delta : Rel → β) : DeltaRel Rel → β :=
  Sum.elim old delta

end DeltaRel

open DeltaRel

/-- Taking the delta side of something defined over the delta variables, or the delta variable
of a variable. -/
class HasDelta (A : Type _) (B : outParam (Type _)) where
  /-- The delta side. -/
  Δ : A → B

export HasDelta (Δ)

/-- The delta side of a variable. -/
instance (priority := low) {Rel : Type _} : HasDelta Rel (DeltaRel Rel) := ⟨Sum.inr⟩

variable {Rel : Type _} {κ : Type _} {α : Type _}

/-- The delta side of an environment: the values read by each `Δ X`. -/
instance : HasDelta (Environment (DeltaRel Rel) κ α) (Environment Rel κ α) :=
  ⟨fun env X ↦ env (.inr X)⟩

/-- The old side of an environment: the values read by each `↑X`. -/
@[coe] abbrev Environment.old (env : Environment (DeltaRel Rel) κ α) : Environment Rel κ α :=
  fun X ↦ env (.inl X)

/-- The old side of an environment, so that `↑env` can be written where an environment over `Rel`
is expected. -/
scoped instance : Coe (Environment (DeltaRel Rel) κ α) (Environment Rel κ α) :=
  ⟨Environment.old⟩

/-- The environment for a delta: `↑X` reads `e X`, and `Δ X` reads `d X`. -/
abbrev Environment.withDelta (e d : Environment Rel κ α) : Environment (DeltaRel Rel) κ α :=
  Sum.elim e d

/-- `Ψ` is a delta of the system `Φ` if one step of `Ψ` moves the delta into the old side, and
leaves on the delta side what `ico Φ` gains from it. -/
def System.IsDelta [AddCommMonoid α] (Φ : System Rel κ α) (Ψ : System (DeltaRel Rel) κ α) :
    Prop :=
  ∀ env : Environment (DeltaRel Rel) κ α,
    ↑(Ψ.ico env) = ↑env + Δ env ∧
      Φ.ico ↑env + Δ (Ψ.ico env) = Φ.ico (↑env + Δ env)

/-- `Ψ` is a semi-naive step for `Φ`: from an environment whose two sides sum to `ico Φ` of its old
side, it produces the next two naive iterates from that old side. -/
def System.IsStep [AddCommMonoid α] (Φ : System Rel κ α) (Ψ : System (DeltaRel Rel) κ α) :
    Prop :=
  ∀ env : Environment (DeltaRel Rel) κ α, ↑env + Δ env = Φ.ico ↑env →
    ↑(Ψ.ico env) = Φ.ico ↑env ∧
      ↑(Ψ.ico env) + Δ (Ψ.ico env) = Φ.ico^[2] ↑env

/-- A step preserves that the two sides sum to `ico Φ` of the old side. -/
theorem System.IsStep.invariant [AddCommMonoid α] {Φ : System Rel κ α}
    {Ψ : System (DeltaRel Rel) κ α} (h : Φ.IsStep Ψ) {env : Environment (DeltaRel Rel) κ α}
    (hEnv : ↑env + Δ env = Φ.ico ↑env) :
    ↑(Ψ.ico env) + Δ (Ψ.ico env) = Φ.ico ↑(Ψ.ico env) :=
  (h env hEnv).2.trans (congrArg Φ.ico (h env hEnv).1).symm

/-- Every delta of a system is a semi-naive step for it. -/
theorem System.IsDelta.isStep [AddCommMonoid α] {Φ : System Rel κ α}
    {Ψ : System (DeltaRel Rel) κ α} (h : Φ.IsDelta Ψ) : Φ.IsStep Ψ :=
  fun env hEnv ↦ ⟨(h env).1.trans hEnv,
    (congrArg (· + Δ (Ψ.ico env)) ((h env).1.trans hEnv)).trans <|
      (h env).2.trans (congrArg Φ.ico hEnv)⟩

/-- Keep the entries of the first argument that would change the second when added to it. -/
def Operator.novel [Zero α] [Add α] [DecidableEq α] : BinaryOperator κ α :=
  .ofFun fun d o p ↦ if o p + d p = o p then 0 else d p

/-- Dropping the entries that would not change `o` leaves the sum unchanged. -/
theorem Operator.add_novel [AddCommMonoid α] [DecidableEq α] (o d : Relation κ α) :
    o + Operator.novel ![d, o] = o + d :=
  funext fun p ↦ show o p + (if o p + d p = o p then 0 else d p) = o p + d p by
    split
    · next h => rw [add_zero, h]
    · rfl

/-- The difference of the first argument from the second: the least value whose join with the
second is at least the first. -/
def Operator.monus [SDiff α] : BinaryOperator κ α :=
  .ofFun fun d o ↦ d \ o

/-- When `+` is the join, adding the difference from `o` is the same as adding all of `d`. -/
theorem Operator.add_monus [Add α] [GeneralizedCoheytingAlgebra α]
    (hAdd : ∀ a b : α, a + b = a ⊔ b) (o d : Relation κ α) :
    o + Operator.monus ![d, o] = o + d :=
  funext fun p ↦ show o p + d p \ o p = o p + d p by rw [hAdd, hAdd, sup_sdiff_self_right]

/-- Prune each delta side of a step against the new old side, using `sub` to remove from the delta
what the old side already accounts for. -/
def System.prune [Add α] (sub : BinaryOperator κ α) (Ψ : System (DeltaRel Rel) κ α) :
    System (DeltaRel Rel) κ α :=
  DeltaRel.elim (fun X ↦ Ψ ↑X) fun X ↦ .binary sub (Ψ (Δ X)) (Ψ ↑X)

/-- The delta side of a pruned step subtracts the new old side from the delta. -/
theorem System.prune_delta [Add α] (sub : BinaryOperator κ α) (Ψ : System (DeltaRel Rel) κ α)
    (env : Environment (DeltaRel Rel) κ α) (X : Rel) :
    Δ ((Ψ.prune sub).ico env) X = sub ![Ψ.ico env (Δ X), Ψ.ico env ↑X] :=
  show (Formula.binary sub (Ψ (.inr X)) (Ψ (.inl X))).eval env = _ from
    congrArg sub (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Pruning a step gives a step, provided that `sub` preserves sums with its second argument. -/
theorem System.IsStep.prune [AddCommMonoid α] {Φ : System Rel κ α}
    {Ψ : System (DeltaRel Rel) κ α} (h : Φ.IsStep Ψ) {sub : BinaryOperator κ α}
    (hSub : ∀ o d : Relation κ α, o + sub ![d, o] = o + d) : Φ.IsStep (Ψ.prune sub) :=
  fun env hEnv ↦
    have hSum : ↑(Ψ.ico env) + Δ ((Ψ.prune sub).ico env) =
        ↑(Ψ.ico env) + Δ (Ψ.ico env) :=
      funext fun X ↦ (congrArg (Ψ.ico env ↑X + ·) (Ψ.prune_delta sub env X)).trans
        (hSub _ _)
    ⟨(h env hEnv).1, hSum.trans (h env hEnv).2⟩

namespace System.IsStep

variable [AddCommMonoid α] {Φ : System Rel κ α} {Ψ : System (DeltaRel Rel) κ α}

/-- At every semi-naive iterate the two sides sum to `ico Φ` of the old side. -/
private theorem old_add_delta_iterate (h : Φ.IsStep Ψ) :
    (n : ℕ) →
      let env := Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))
      ↑env + Δ env = Φ.ico ↑env
| 0 => zero_add _
| n + 1 =>
  Function.iterate_succ_apply' Ψ.ico n _ ▸ h.invariant (old_add_delta_iterate h n)

/-- After `n` semi-naive steps the old side is the `n`th naive iterate. -/
theorem iterate_old (h : Φ.IsStep Ψ) :
    (n : ℕ) → ↑(Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))) = Φ.ico^[n] 0
| 0 => rfl
| n + 1 =>
  Function.iterate_succ_apply' Ψ.ico n _ ▸
  Function.iterate_succ_apply' Φ.ico n _ ▸
  (h _ (h.old_add_delta_iterate n)).1.trans (congrArg Φ.ico (iterate_old h n))

/-- After `n` semi-naive steps the two sides together are the next naive iterate. -/
theorem iterate_old_add_delta (h : Φ.IsStep Ψ) (n : ℕ) :
    let env := Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))
    ↑env + Δ env = Φ.ico^[n + 1] 0 :=
  (h.old_add_delta_iterate n).trans <|
    (congrArg Φ.ico (h.iterate_old n)).trans (Function.iterate_succ_apply' Φ.ico n _).symm

/-- An old side reached by semi-naive evaluation that `ico Φ` fixes is the least fixed point. -/
private theorem iterate_old_eq_lfp_of_fixed [CompleteLattice α] [IsBotZeroClass α] [Φ.Monotone]
    (h : Φ.IsStep Ψ) {n : ℕ}
    (hFixed : Φ.ico ↑(Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))) =
      ↑(Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0)))) :
    ↑(Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))) = Φ.lfp :=
  have hZero : (0 : Environment Rel κ α) = ⊥ :=
    le_antisymm (fun _ _ ↦ IsBotZeroClass.isBot_zero _) bot_le
  le_antisymm ((h.iterate_old n).trans_le (hZero ▸ Φ.iterate_ico_le_lfp n))
    (OrderHom.lfp_le_fixed ⟨Φ.ico, Φ.monotone⟩ hFixed)

/-- Semi-naive evaluation may stop when a step leaves the old side unchanged: it is then the least
fixed point of `Φ`. -/
theorem iterate_old_eq_lfp [CompleteLattice α] [IsBotZeroClass α] [Φ.Monotone] (h : Φ.IsStep Ψ)
    {n : ℕ}
    (hStable : (Ψ.ico^[n + 1] (Environment.withDelta 0 (Φ.ico 0)) : Environment Rel κ α) =
      ↑(Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0)))) :
    ↑(Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))) = Φ.lfp :=
  h.iterate_old_eq_lfp_of_fixed <| (h _ (h.old_add_delta_iterate n)).1.symm.trans <|
    (congrArg Environment.old (Function.iterate_succ_apply' Ψ.ico n _)).symm.trans hStable

/-- Semi-naive evaluation may also stop when the delta side is empty. -/
theorem iterate_old_eq_lfp_of_delta [CompleteLattice α] [IsBotZeroClass α] [Φ.Monotone]
    (h : Φ.IsStep Ψ) {n : ℕ}
    (hEmpty : Δ (Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))) = 0) :
    ↑(Ψ.ico^[n] (Environment.withDelta 0 (Φ.ico 0))) = Φ.lfp :=
  h.iterate_old_eq_lfp_of_fixed <|
    (h.old_add_delta_iterate n).symm.trans (hEmpty.symm ▸ add_zero _)

end System.IsStep


/-- The operator adding its two arguments, such as the union of two rules. -/
def Operator.add [Add α] : BinaryOperator κ α := .ofFun (· + ·)

namespace Operator

variable [AddCommMonoid α]

/-- Jointly distributing over `+` means preserving the sum of two argument tuples. -/
private theorem apply_add_jointly (func : Operator N κ α)
    [h : func.DistributesJointly (add : BinaryOperator κ α)] (Xs Ds : Fin N → Relation κ α) :
    func (Xs + Ds) = func Xs + func Ds :=
  h.distributesJointly fun n ↦ ![Xs n, Ds n]

/-- Separately distributing over `+` means preserving sums in any one argument. -/
private theorem apply_update_add (func : Operator N κ α)
    [h : func.DistributesSeparately (add : BinaryOperator κ α)] (Xs : Fin N → Relation κ α)
    (n : Fin N) (X Y : Relation κ α) :
    func (Function.update Xs n (X + Y)) =
      func (Function.update Xs n X) + func (Function.update Xs n Y) :=
  h.distributeSeparately n Xs ![X, Y]

/-- The arguments of the delta term for position `n`: new before `n`, the delta at `n`, and old
after `n`. -/
def deltaArgs {β : Type _} (old d new : Fin N → β) (n : Fin N) : Fin N → β :=
  fun m ↦ if m < n then new m else if m = n then d m else old m

/-- An operator that distributes separately over `+` gains from `Ds` the sum of one term for each
argument position. -/
private theorem apply_add_separately (func : Operator N κ α)
    [func.DistributesSeparately (add : BinaryOperator κ α)] (Xs Ds : Fin N → Relation κ α) :
    func (Xs + Ds) = func Xs + ∑ n, func (deltaArgs Xs Ds (Xs + Ds) n) := by
  -- Replace the first `k` arguments of `Xs` by their new values, one at a time.
  have step (k : ℕ) (hk : k ≤ N) :
      func (fun m ↦ if m.val < k then Xs m + Ds m else Xs m) =
        func Xs + ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < k),
          func (deltaArgs Xs Ds (Xs + Ds) n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let n : Fin N := ⟨k, hk⟩
      let prior : Fin N → Relation κ α := fun m ↦ if m.val < k then Xs m + Ds m else Xs m
      have hNext : (fun m : Fin N ↦ if m.val < k + 1 then Xs m + Ds m else Xs m) =
          Function.update prior n (Xs n + Ds n) := by
        funext m
        rcases eq_or_ne m n with rfl | hm
        · simp [n]
        · have : m.val ≠ k := fun h ↦ hm (Fin.ext h)
          simp [prior, hm, show m.val < k + 1 ↔ m.val < k by omega]
      have hPrior : Function.update prior n (Xs n) = prior :=
        Function.update_eq_self_iff.2 (by simp [prior, n])
      have hDelta : Function.update prior n (Ds n) = deltaArgs Xs Ds (Xs + Ds) n := by
        funext m
        rcases eq_or_ne m n with rfl | hm
        · simp [deltaArgs]
        · simp only [Function.update_of_ne hm, deltaArgs, ite_eq_right hm]
          rfl
      have hFilter : (Finset.univ.filter fun m : Fin N ↦ m.val < k + 1) =
          insert n (Finset.univ.filter fun m : Fin N ↦ m.val < k) := by
        ext m
        simp [n, Fin.ext_iff]
        omega
      rw [hNext, apply_update_add func, hPrior, hDelta, ih (Nat.le_of_succ_le hk), hFilter,
        Finset.sum_insert (by simp [n]), add_assoc, add_comm (Finset.sum _ _)]
  have h := step N le_rfl
  simp only [Fin.is_lt, ite_true, Finset.filter_true] at h
  exact h

/-- An operator annihilated by `0` returns `0` when any one of its arguments is `0`. -/
private theorem apply_eq_zero {func : Operator N κ α} (h : func.AnnihilatedBy 0)
    {Xs : Fin N → Relation κ α} {n : Fin N} (hZero : Xs n = 0) : func Xs = 0 :=
  (congrArg func (Function.update_eq_self_iff.2 hZero.symm)).symm.trans
    (h.distributeSeparately n Xs Fin.elim0)

end Operator

namespace Formula

variable {Rel' : Type _}

/-- The sum of two formulas. -/
instance [Add α] : Add (Formula Rel κ α) := ⟨binary Operator.add⟩

/-- Replace every variable `X` of a formula by the formula `σ X`. -/
def subst (σ : Rel → Formula Rel' κ α) : Formula Rel κ α → Formula Rel' κ α
| .var X => σ X
| .op func args => .op func fun n ↦ subst σ (args n)

/-- Evaluating after substitution binds each variable to the value of its replacement. -/
theorem eval_subst (σ : Rel → Formula Rel' κ α) (env : Environment Rel' κ α) :
    (φ : Formula Rel κ α) → (φ.subst σ).eval env = φ.eval fun X ↦ (σ X).eval env
| .var _ => rfl
| .op func _ => congrArg func (funext fun _ ↦ eval_subst σ env _)

/-- The formula reading the old value of every variable. -/
def toOld (φ : Formula Rel κ α) : Formula (DeltaRel Rel) κ α :=
  φ.subst fun X : Rel ↦ .var (↑X : DeltaRel Rel)

/-- The formula reading the new value of every variable, its old value plus its delta. -/
def toNew [Add α] (φ : Formula Rel κ α) : Formula (DeltaRel Rel) κ α :=
  φ.subst fun X : Rel ↦ .var (↑X : DeltaRel Rel) + .var (Δ X)

/-- `toOld` evaluates `φ` on the old side. -/
theorem eval_toOld (φ : Formula Rel κ α) (env : Environment (DeltaRel Rel) κ α) :
    φ.toOld.eval env = φ.eval ↑env :=
  eval_subst ..

/-- `toNew` evaluates `φ` at the old side plus the delta side. -/
theorem eval_toNew [Add α] (φ : Formula Rel κ α) (env : Environment (DeltaRel Rel) κ α) :
    φ.toNew.eval env = φ.eval (↑env + Δ env) :=
  eval_subst ..

/-- The sum of a list of formulas. -/
def sum [Zero α] [Add α] : List (Formula Rel κ α) → Formula Rel κ α
| [] => const 0
| [φ] => φ
| φ :: ψ :: l => φ + sum (ψ :: l)

/-- A sum of formulas evaluates to the sum of their values. -/
theorem eval_sum [AddCommMonoid α] (env : Environment Rel κ α) :
    (l : List (Formula Rel κ α)) → (sum l).eval env = (l.map (·.eval env)).sum
| [] => rfl
| [_] => (add_zero _).symm
| _ :: ψ :: l => congrArg _ (eval_sum env (ψ :: l))

/-- The delta term of an operator for position `n`: the arguments before `n` read their new
values, argument `n` reads its delta, and the arguments after `n` read their old values. -/
def deltaTerm [Add α] (func : Operator N κ α) (args : Fin N → Formula Rel κ α)
    (δ : Fin N → Formula (DeltaRel Rel) κ α) (n : Fin N) : Formula (DeltaRel Rel) κ α :=
  .op func (Operator.deltaArgs (fun m ↦ (args m).toOld) δ (fun m ↦ (args m).toNew) n)

variable [AddCommMonoid α]

/-- `ψ` is a delta of `φ`: it computes what `φ` gains when the delta is added to the old side. -/
def IsDelta (φ : Formula Rel κ α) (ψ : Formula (DeltaRel Rel) κ α) : Prop :=
  ∀ env : Environment (DeltaRel Rel) κ α,
    φ.eval (↑env + Δ env) = φ.eval ↑env + ψ.eval env

/-- The rules for building a delta `ψ` of a formula `φ`. -/
inductive Delta : Formula Rel κ α → Formula (DeltaRel Rel) κ α → Prop
/-- A variable gains its delta side. -/
| var (X : Rel) : Delta (.var X) (.var (Δ X))
/-- A constant formula gains nothing. -/
| const (X : Relation κ α) : Delta (Formula.const X) (Formula.const 0)
/-- A sum gains what its two summands gain. -/
| add {φ ψ δ ε} (hφ : Delta φ δ) (hψ : Delta ψ ε) : Delta (φ + ψ) (δ + ε)
/-- An operator that distributes jointly over `+` is applied to the deltas of its arguments. -/
| jointly {N} {func : Operator N κ α}
    [hFunc : func.DistributesJointly (Operator.add : BinaryOperator κ α)] {args δ}
    (h : ∀ n, Delta (args n) (δ n)) : Delta (.op func args) (.op func δ)
/-- An operator that distributes separately over `+` has one delta term for each argument. -/
| separately {N} {func : Operator N κ α}
    [hFunc : func.DistributesSeparately (Operator.add : BinaryOperator κ α)] {args δ}
    (h : ∀ n, Delta (args n) (δ n)) :
    Delta (.op func args) (sum ((List.finRange N).map (deltaTerm func args δ)))
/-- If `0` also annihilates the operator, the terms of arguments that gain nothing may be
omitted: `ns` lists the positions whose terms are kept. -/
| annihilated {N} {func : Operator N κ α}
    [hFunc : func.DistributesSeparately (Operator.add : BinaryOperator κ α)] {args δ}
    (hZero : func.AnnihilatedBy 0) (h : ∀ n, Delta (args n) (δ n)) (ns : List (Fin N))
    (hNodup : ns.Nodup) (hOmit : ∀ n ∉ ns, ∀ env, (δ n).eval env = 0) :
    Delta (.op func args) (sum (ns.map (deltaTerm func args δ)))
/-- A delta may be replaced by any formula with the same value. -/
| congr {φ ψ χ} (h : Delta φ ψ) (hEq : ∀ env, ψ.eval env = χ.eval env) : Delta φ χ

/-- The delta terms of a separately distributing operator, given deltas of its arguments. -/
private theorem isDelta_terms {func : Operator N κ α}
    [func.DistributesSeparately (Operator.add : BinaryOperator κ α)]
    {args : Fin N → Formula Rel κ α} {δ : Fin N → Formula (DeltaRel Rel) κ α}
    (h : ∀ n, (args n).IsDelta (δ n)) (env : Environment (DeltaRel Rel) κ α) :
    (Formula.op func args).eval (↑env + Δ env) =
      (Formula.op func args).eval ↑env + ∑ n, (deltaTerm func args δ n).eval env := by
  have hNew : (fun m ↦ (args m).eval (↑env + Δ env)) =
      (fun m ↦ (args m).eval ↑env) + fun m ↦ (δ m).eval env :=
    funext fun m ↦ h m env
  have hTerm (n : Fin N) : (deltaTerm func args δ n).eval env =
      func (Operator.deltaArgs (fun m ↦ (args m).eval ↑env) (fun m ↦ (δ m).eval env)
        ((fun m ↦ (args m).eval ↑env) + fun m ↦ (δ m).eval env) n) :=
    congrArg func <| funext fun m ↦ by
      simp only [Operator.deltaArgs, apply_ite (fun φ : Formula (DeltaRel Rel) κ α ↦ φ.eval env),
        eval_toOld, eval_toNew, ← hNew]
  simp only [eval, hNew, hTerm, Operator.apply_add_separately]

/-- Every delta built by the rules computes what its formula gains. -/
theorem Delta.isDelta {φ : Formula Rel κ α} {ψ : Formula (DeltaRel Rel) κ α} :
    Delta φ ψ → φ.IsDelta ψ
| .var _ => fun _ ↦ rfl
| .const X => fun _ ↦ (add_zero X).symm
| .add hφ hψ => fun env ↦
  (congrArg₂ (· + ·) (hφ.isDelta env) (hψ.isDelta env)).trans (add_add_add_comm ..)
| .jointly (func := func) (hFunc := _) h => fun env ↦
  (congrArg func (funext fun n ↦ (h n).isDelta env)).trans (Operator.apply_add_jointly func _ _)
| .separately (N := N) (hFunc := _) h => fun env ↦
  (isDelta_terms (fun n ↦ (h n).isDelta) env).trans <| congrArg _ <|
    (Fin.sum_univ_def _).trans <| Eq.symm <| (eval_sum ..).trans (congrArg _ (List.map_map ..))
| .annihilated (func := func) (args := args) (δ := δ) (hFunc := _) hZero h ns hNodup hOmit =>
  fun env ↦
    have hVanish : ∀ n ∈ Finset.univ, n ∉ ns.toFinset → (deltaTerm func args δ n).eval env = 0 :=
      fun n _ hn ↦ Operator.apply_eq_zero hZero (n := n) <| by
        simpa [Operator.deltaArgs] using hOmit n (mt List.mem_toFinset.2 hn) env
    (isDelta_terms (fun n ↦ (h n).isDelta) env).trans <| congrArg _ <|
      (Finset.sum_subset (Finset.subset_univ _) hVanish).symm.trans <|
        (List.sum_toFinset _ hNodup).trans <| Eq.symm <|
          (eval_sum ..).trans (congrArg _ (List.map_map ..))
| .congr h hEq => fun env ↦ hEq env ▸ h.isDelta env

end Formula

/-- The delta system with delta formulas `δ`: each old side absorbs its delta side, and each delta
side is computed by `δ`. -/
def System.ofDeltas [Add α] (δ : Rel → Formula (DeltaRel Rel) κ α) : System (DeltaRel Rel) κ α :=
  DeltaRel.elim (fun X ↦ .var ↑X + .var (Δ X)) δ

/-- The delta systems of `Φ` built by the rules for each of its formulas. -/
inductive System.Delta [AddCommMonoid α] (Φ : System Rel κ α) :
    System (DeltaRel Rel) κ α → Prop
/-- Assemble a delta system from a delta of each formula. -/
| ofDeltas {δ : Rel → Formula (DeltaRel Rel) κ α} (h : ∀ X, (Φ X).Delta (δ X)) :
  System.Delta Φ (System.ofDeltas δ)

/-- Every delta system built by the rules is a delta of the system. -/
theorem System.Delta.isDelta [AddCommMonoid α] {Φ : System Rel κ α}
    {Ψ : System (DeltaRel Rel) κ α} : Φ.Delta Ψ → Φ.IsDelta Ψ
| .ofDeltas h => fun env ↦ ⟨rfl, funext fun X ↦ ((h X).isDelta env).symm⟩

end LFPL
