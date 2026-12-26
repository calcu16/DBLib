/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

public import DBLib.LFPL.Distributivity

/-!
Delta formulas for semi-naive evaluation. Split an environment into the values `old` that were
already known and the values `d` that are new. A delta of a formula is a formula over two copies
of the variables, `Sum.inl X` for `old X` and `Sum.inr X` for `d X`, which computes what the
formula gains from `d`: joining it with the value at `old` gives the value at `old ⊔ d`.

A delta is specified by this equation alone, so a formula has many of them. The lemmas build one
node by node. An operator that distributes over binary joins jointly in its arguments is applied
to the deltas of its arguments. One that distributes separately in each argument gives a join with
one term for each argument position. Any formula with the same value may be substituted for a
delta, for example to remove terms that an annihilating operator sends to `⊥`.

Key declarations:

* `LFPL.Formula.IsDelta` and `LFPL.System.IsDelta`
* `LFPL.Formula.isDelta_op_jointly`
* `LFPL.Formula.isDelta_op_separately`
* `LFPL.Formula.isDelta_binary_jointly` and `LFPL.Formula.isDelta_binary_separately`
* `LFPL.Formula.IsDelta.congr`
-/

@[expose] public section

namespace LFPL

variable [SemilatticeSup α] [OrderBot α]

namespace Operator

/-- The join of two relations, as computed by the binary join operator. -/
private lemma sup_pair (X Y : Relation κ α) : Finset.univ.sup ![X, Y] = X ⊔ Y := by
  simp [Fin.univ_succ]

/-- Jointly distributing over binary joins means preserving the join of two argument tuples. -/
private lemma apply_sup_jointly (func : Operator N κ α)
    [func.DistributesJointly (Finset.univ.sup : Operator 2 κ α)] (Xs Ds : Fin N → Relation κ α) :
    func (Xs ⊔ Ds) = func Xs ⊔ func Ds := by
  have h := Operator.distributesJointly (func := func)
    (op := (Finset.univ.sup : Operator 2 κ α)) (Xs := fun n ↦ ![Xs n, Ds n])
  have hArgs : ((Finset.univ.sup : Operator 2 κ α) ∘ fun n ↦ ![Xs n, Ds n]) = Xs ⊔ Ds :=
    funext fun n ↦ sup_pair _ _
  have hColumns : (func ∘ flip fun n ↦ ![Xs n, Ds n]) = ![func Xs, func Ds] :=
    funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rwa [hArgs, hColumns, sup_pair] at h

/-- Separately distributing over binary joins means preserving joins in any one argument. -/
private lemma apply_update_sup (func : Operator N κ α)
    [h : func.DistributesSeparately (Finset.univ.sup : Operator 2 κ α)]
    (Xs : Fin N → Relation κ α) (n : Fin N) (X Y : Relation κ α) :
    func (Function.update Xs n (X ⊔ Y)) =
      func (Function.update Xs n X) ⊔ func (Function.update Xs n Y) := by
  have hColumns : func ∘ (Function.update Xs n ∘ ![X, Y]) =
      ![func (Function.update Xs n X), func (Function.update Xs n Y)] :=
    funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [← sup_pair X Y, h.distributeSeparately n Xs ![X, Y], hColumns, sup_pair]

/-- The arguments of the delta term for position `n`: new before `n`, the delta at `n`, and old
after `n`. -/
private def deltaArgs (old d new : Fin N → β) (n : Fin N) : Fin N → β :=
  fun m ↦ if m < n then new m else if m = n then d m else old m

/-- An operator that distributes separately over binary joins gains from `Ds` the join of one
term for each argument position. -/
private lemma apply_sup_separately (func : Operator N κ α)
    [func.DistributesSeparately (Finset.univ.sup : Operator 2 κ α)] (Xs Ds : Fin N → Relation κ α) :
    func (Xs ⊔ Ds) = func Xs ⊔ Finset.univ.sup fun n ↦ func (deltaArgs Xs Ds (Xs ⊔ Ds) n) := by
  -- Replace the first `k` arguments of `Xs` by their new values, one at a time.
  have step (k : ℕ) (hk : k ≤ N) :
      func (fun m ↦ if m.val < k then Xs m ⊔ Ds m else Xs m) =
        func Xs ⊔ (Finset.univ.filter fun n : Fin N ↦ n.val < k).sup
          fun n ↦ func (deltaArgs Xs Ds (Xs ⊔ Ds) n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let n : Fin N := ⟨k, hk⟩
      let prior : Fin N → Relation κ α := fun m ↦ if m.val < k then Xs m ⊔ Ds m else Xs m
      have hNext : (fun m : Fin N ↦ if m.val < k + 1 then Xs m ⊔ Ds m else Xs m) =
          Function.update prior n (Xs n ⊔ Ds n) := by
        funext m
        rcases eq_or_ne m n with rfl | hm
        · simp [n]
        · have : m.val ≠ k := fun h ↦ hm (Fin.ext h)
          simp [prior, hm, show m.val < k + 1 ↔ m.val < k by omega]
      have hPrior : Function.update prior n (Xs n) = prior :=
        Function.update_eq_self_iff.2 (by simp [prior, n])
      have hDelta : Function.update prior n (Ds n) = deltaArgs Xs Ds (Xs ⊔ Ds) n := by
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
      rw [hNext, apply_update_sup func, hPrior, hDelta, ih (Nat.le_of_succ_le hk), hFilter,
        Finset.sup_insert, sup_assoc, sup_comm (Finset.sup _ _)]
  have h := step N le_rfl
  simp only [Fin.is_lt, ite_true, Finset.filter_true] at h
  exact h

omit [SemilatticeSup α] [OrderBot α] in
/-- An operator annihilated by `X` in argument `n` returns `X` when that argument is `X`. -/
theorem AnnihilatedByAt.apply_eq {func : Operator N κ α} {X : Relation κ α} {n : Fin N}
    (h : func.AnnihilatedByAt X n) {Xs : Fin N → Relation κ α} (hX : Xs n = X) : func Xs = X := by
  have := h Xs Fin.elim0
  rwa [Function.const_apply, Function.update_eq_self_iff.2 hX.symm] at this

end Operator

variable {Rel : Type _} {Rel' : Type _}

namespace Formula

/-- Replace every variable `X` of a formula by the formula `σ X`. -/
def subst (σ : Rel → Formula Rel' κ α) : Formula Rel κ α → Formula Rel' κ α
| .var X => σ X
| .op func args => .op func fun n ↦ subst σ (args n)

omit [SemilatticeSup α] [OrderBot α] in
/-- Evaluating after substitution evaluates `φ` with each variable bound to the value of its
replacement. -/
theorem eval_subst (σ : Rel → Formula Rel' κ α) (env : Environment Rel' κ α)
    (φ : Formula Rel κ α) : (φ.subst σ).eval env = φ.eval fun X ↦ (σ X).eval env := by
  induction φ with
  | var X => rfl
  | op func args ih => exact congrArg func (funext ih)

/-- The formula reading the old value of every variable. -/
def toOld (φ : Formula Rel κ α) : Formula (Rel ⊕ Rel) κ α :=
  φ.subst fun X ↦ .var (.inl X)

/-- The formula reading the new value of every variable, the join of its old value and delta. -/
def toNew (φ : Formula Rel κ α) : Formula (Rel ⊕ Rel) κ α :=
  φ.subst fun X ↦ binary Finset.univ.sup (.var (.inl X)) (.var (.inr X))

omit [SemilatticeSup α] [OrderBot α] in
/-- `toOld` evaluates `φ` at the old environment. -/
theorem eval_toOld (φ : Formula Rel κ α) (old d : Environment Rel κ α) :
    φ.toOld.eval (Sum.elim old d) = φ.eval old :=
  eval_subst ..

/-- `toNew` evaluates `φ` at the join of the old environment and the delta. -/
theorem eval_toNew (φ : Formula Rel κ α) (old d : Environment Rel κ α) :
    φ.toNew.eval (Sum.elim old d) = φ.eval (old ⊔ d) := by
  refine (eval_subst ..).trans (congrArg φ.eval (funext fun X ↦ ?_))
  refine (congrArg Finset.univ.sup ?_).trans (Operator.sup_pair (old X) (d X))
  exact funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- `ψ` is a delta of `φ`: it computes what `φ` gains when the environment grows by `d`. -/
def IsDelta (φ : Formula Rel κ α) (ψ : Formula (Rel ⊕ Rel) κ α) : Prop :=
  ∀ old d : Environment Rel κ α, φ.eval (old ⊔ d) = φ.eval old ⊔ ψ.eval (Sum.elim old d)

omit [OrderBot α] in
/-- A delta may be replaced by any formula with the same value. -/
theorem IsDelta.congr {φ : Formula Rel κ α} {ψ χ : Formula (Rel ⊕ Rel) κ α} (h : φ.IsDelta ψ)
    (heq : ∀ env, ψ.eval env = χ.eval env) : φ.IsDelta χ :=
  fun old d ↦ heq _ ▸ h old d

omit [OrderBot α] in
/-- The delta of a variable is its delta variable. -/
theorem isDelta_var (X : Rel) : IsDelta (.var X : Formula Rel κ α) (.var (.inr X)) :=
  fun _ _ ↦ rfl

/-- A constant formula gains nothing. -/
theorem isDelta_const (X : Relation κ α) : IsDelta (const X : Formula Rel κ α) (const ⊥) :=
  fun _ _ ↦ (sup_bot_eq X).symm

/-- An operator that distributes jointly over binary joins is applied to the deltas of its
arguments. -/
theorem isDelta_op_jointly {func : Operator N κ α}
    [func.DistributesJointly (Finset.univ.sup : Operator 2 κ α)]
    {args : Fin N → Formula Rel κ α} {δ : Fin N → Formula (Rel ⊕ Rel) κ α}
    (h : ∀ n, (args n).IsDelta (δ n)) : IsDelta (.op func args) (.op func δ) := by
  intro old d
  have hArgs : (fun n ↦ (args n).eval (old ⊔ d)) =
      (fun n ↦ (args n).eval old) ⊔ fun n ↦ (δ n).eval (Sum.elim old d) :=
    funext fun n ↦ h n old d
  simp only [eval, hArgs, Operator.apply_sup_jointly]

/-- An operator that distributes separately over binary joins has a delta with one term for each
argument position `n`: new before `n`, the delta at `n`, and old after `n`. -/
theorem isDelta_op_separately {func : Operator N κ α}
    [func.DistributesSeparately (Finset.univ.sup : Operator 2 κ α)]
    {args : Fin N → Formula Rel κ α} {δ : Fin N → Formula (Rel ⊕ Rel) κ α}
    (h : ∀ n, (args n).IsDelta (δ n)) :
    IsDelta (.op func args) (.op Finset.univ.sup fun n ↦ .op func fun m ↦
      if m < n then (args m).toNew else if m = n then δ m else (args m).toOld) := by
  intro old d
  have hArgs : (fun n ↦ (args n).eval (old ⊔ d)) =
      (fun n ↦ (args n).eval old) ⊔ fun n ↦ (δ n).eval (Sum.elim old d) :=
    funext fun n ↦ h n old d
  have hTerms (n : Fin N) :
      (fun m ↦ (if m < n then (args m).toNew else if m = n then δ m else (args m).toOld).eval
        (Sum.elim old d)) =
      Operator.deltaArgs (fun m ↦ (args m).eval old) (fun m ↦ (δ m).eval (Sum.elim old d))
        ((fun m ↦ (args m).eval old) ⊔ fun m ↦ (δ m).eval (Sum.elim old d)) n := by
    funext m
    simp only [Operator.deltaArgs, apply_ite (eval (Sum.elim old d)), eval_toNew, eval_toOld,
      ← hArgs]
  simp only [eval, hArgs, hTerms, Operator.apply_sup_separately]

/-- `isDelta_op_jointly` for a binary operator. -/
theorem isDelta_binary_jointly {func : Operator 2 κ α}
    [func.DistributesJointly (Finset.univ.sup : Operator 2 κ α)]
    {φ ψ : Formula Rel κ α} {δ ε : Formula (Rel ⊕ Rel) κ α} (hφ : φ.IsDelta δ) (hψ : ψ.IsDelta ε) :
    IsDelta (binary func φ ψ) (binary func δ ε) :=
  isDelta_op_jointly (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)

/-- `isDelta_op_separately` for a binary operator: one term changes the left argument, and the
other changes the right argument with the left one already new. -/
theorem isDelta_binary_separately {func : Operator 2 κ α}
    [func.DistributesSeparately (Finset.univ.sup : Operator 2 κ α)]
    {φ ψ : Formula Rel κ α} {δ ε : Formula (Rel ⊕ Rel) κ α} (hφ : φ.IsDelta δ) (hψ : ψ.IsDelta ε) :
    IsDelta (binary func φ ψ)
      (binary Finset.univ.sup (binary func δ ψ.toOld) (binary func φ.toNew ε)) :=
  (isDelta_op_separately (args := ![φ, ψ]) (δ := ![δ, ε])
      (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)).congr fun _ ↦
    congrArg Finset.univ.sup <| funext <| Fin.forall_fin_two.2
      ⟨congrArg func <| funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
        congrArg func <| funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩

end Formula

namespace System

/-- `Δ` is a delta of the system `Φ` when each formula of `Δ` is a delta of that of `Φ`. -/
def IsDelta (Φ : System Rel κ α) (Δ : Rel → Formula (Rel ⊕ Rel) κ α) : Prop :=
  ∀ X, (Φ X).IsDelta (Δ X)

omit [OrderBot α] in
/-- A delta of a system computes what the immediate consequence operator gains. -/
theorem IsDelta.ico_sup {Φ : System Rel κ α} {Δ : Rel → Formula (Rel ⊕ Rel) κ α}
    (h : Φ.IsDelta Δ) (old d : Environment Rel κ α) :
    Φ.ico (old ⊔ d) = Φ.ico old ⊔ fun X ↦ (Δ X).eval (Sum.elim old d) :=
  funext fun X ↦ h X old d

end System

end LFPL
