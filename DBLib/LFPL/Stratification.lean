/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

public import DBLib.LFPL.Basic

/-!
Stratified evaluation of a system. A stratification assigns a stratum to each variable so that a
formula reads only variables whose stratum is at most that of the variable it defines. Mutually
recursive variables therefore share a stratum. A stratum may hold more than one strongly
connected component.

`System.restrict` keeps the formulas of a set of variables and reads every other variable as a
constant. This gives the system of the strata below `k`, of the strata up to `k`, and of the
stratum `k` alone. Each stratum is required to be monotone in its own variables, but it need not
be monotone in the lower ones, as when it negates them. The whole system then may have no least
fixed point. Its stratified model is instead least stratum by stratum: among the fixed points
agreeing with it below a stratum, it is the smallest on that stratum. Whenever the system has a
least fixed point, as a monotone system does, this model is it.

Key declarations:

* `LFPL.Stratification.validFor`
* `LFPL.System.restrict`
* `LFPL.System.IsStratumLeast`
* `LFPL.Stratification.isStratumLeast_glue`
* `LFPL.Stratification.model`, `LFPL.Stratification.isStratumLeast_model` and
  `LFPL.Stratification.model_eq_of_isLeast`
* `LFPL.Stratification.iterateModel` and `LFPL.Stratification.iterateModel_eq_model`
-/

@[expose] public section

namespace LFPL

/-- An assignment of a stratum to each variable. -/
abbrev Stratification (Rel : Type _) (Strata : Type _) : Type _ := Rel → Strata

variable {Rel : Type _} {Strata : Type _} {κ : Type _} {α : Type _}

namespace Formula

/-- The variables occurring in a formula. -/
def vars : Formula Rel κ α → Set Rel
| .var X => {X}
| .op _ args => ⋃ n, (args n).vars

/-- The value of a formula depends only on the variables occurring in it. -/
theorem eval_congr {φ : Formula Rel κ α} {env env' : Environment Rel κ α}
    (h : ∀ X ∈ φ.vars, env X = env' X) : φ.eval env = φ.eval env' := by
  induction φ with
  | var X => exact h X rfl
  | op func args ih =>
    exact congrArg func (funext fun n ↦ ih n fun X hX ↦ h X (Set.mem_iUnion.2 ⟨n, hX⟩))

/-- Keep the variables satisfying `p` and replace each other variable `X` by the constant
`outer X`. -/
def restrict (p : Rel → Prop) [DecidablePred p] (outer : Environment Rel κ α) :
    Formula Rel κ α → Formula {X // p X} κ α
| .var X => if h : p X then .var ⟨X, h⟩ else const (outer X)
| .op func args => .op func fun n ↦ restrict p outer (args n)

end Formula

/-- The environment reading `env` on the variables satisfying `p` and `outer` on the others. -/
def Environment.extend {p : Rel → Prop} [DecidablePred p] (env : Environment {X // p X} κ α)
    (outer : Environment Rel κ α) : Environment Rel κ α :=
  fun X ↦ if h : p X then env ⟨X, h⟩ else outer X

/-- On a variable satisfying `p`, the extended environment reads `env`. -/
theorem Environment.extend_of_pos {p : Rel → Prop} [DecidablePred p]
    (env : Environment {X // p X} κ α)
    (outer : Environment Rel κ α) {X : Rel} (h : p X) : env.extend outer X = env ⟨X, h⟩ :=
  dite_eq_left h

/-- On a variable not satisfying `p`, the extended environment reads `outer`. -/
theorem Environment.extend_of_neg {p : Rel → Prop} [DecidablePred p]
    (env : Environment {X // p X} κ α)
    (outer : Environment Rel κ α) {X : Rel} (h : ¬p X) : env.extend outer X = outer X :=
  dite_eq_right h

/-- A restricted formula is the original one evaluated in the extended environment. -/
theorem Formula.eval_restrict (p : Rel → Prop) [DecidablePred p] (outer : Environment Rel κ α)
    (env : Environment {X // p X} κ α) (φ : Formula Rel κ α) :
    (φ.restrict p outer).eval env = φ.eval (env.extend outer) := by
  induction φ with
  | var X =>
    by_cases h : p X
    · simp [Formula.restrict, Formula.eval, Environment.extend, h]
    · simp [Formula.restrict, Formula.eval, Formula.const, Operator.const, Environment.extend, h]
  | op func args ih => exact congrArg func (funext ih)

namespace System

/-- The system defining only the variables satisfying `p`, with each other variable `X` held at
`outer X`. -/
def restrict (Φ : System Rel κ α) (p : Rel → Prop) [DecidablePred p]
    (outer : Environment Rel κ α) : System {X // p X} κ α :=
  fun X ↦ (Φ X).restrict p outer

/-- The immediate consequence operator of a restricted system evaluates the original formulas in
the extended environment. -/
theorem ico_restrict (Φ : System Rel κ α) (p : Rel → Prop) [DecidablePred p]
    (outer : Environment Rel κ α) (env : Environment {X // p X} κ α) (X : {X // p X}) :
    (Φ.restrict p outer).ico env X = (Φ X).eval (env.extend outer) :=
  Formula.eval_restrict ..

/-- `m` is a fixed point that is least stratum by stratum: it is at most any other fixed point at
a variable, provided the two agree on all lower strata. -/
def IsStratumLeast [Preorder α] [LT Strata] (Φ : System Rel κ α)
    (s : Stratification Rel Strata) (m : Environment Rel κ α) : Prop :=
  Φ.ico m = m ∧ ∀ e, Φ.ico e = e → ∀ X, (∀ Z, s Z < s X → m Z = e Z) → m X ≤ e X

/-- There is at most one stratum-least fixed point over well-founded strata. -/
theorem IsStratumLeast.unique [PartialOrder α] [LT Strata] [WellFoundedLT Strata]
    {Φ : System Rel κ α} {s : Stratification Rel Strata} {m m' : Environment Rel κ α}
    (h : Φ.IsStratumLeast s m) (h' : Φ.IsStratumLeast s m') : m = m' := by
  have agree (k : Strata) : ∀ X, s X = k → m X = m' X := by
    induction k using WellFoundedLT.induction with
    | _ k ih =>
      intro X hX
      have lower : ∀ Z, s Z < s X → m Z = m' Z := fun Z hZ ↦ ih (s Z) (hX ▸ hZ) Z rfl
      exact le_antisymm (h.2 m' h'.1 X lower) (h'.2 m h.1 X fun Z hZ ↦ (lower Z hZ).symm)
  exact funext fun X ↦ agree (s X) X rfl

end System

namespace Stratification

/-- Every formula reads only variables in strata at most that of the variable it defines. -/
def validFor [LE Strata] (s : Stratification Rel Strata) (Φ : System Rel κ α) : Prop :=
  ∀ X Y, X ∈ (Φ Y).vars → s X ≤ s Y

/-- Combine values for the strata below `k` with values for the stratum `k`. -/
def glue [PartialOrder Strata] [DecidableLT Strata] {s : Stratification Rel Strata} {k : Strata}
    (low : Environment {X // s X < k} κ α) (top : Environment {X // s X = k} κ α) :
    Environment {X // s X ≤ k} κ α :=
  fun X ↦ if h : s X.val < k then low ⟨X.val, h⟩ else top ⟨X.val, X.property.eq_of_not_lt h⟩

variable [PartialOrder Strata] [DecidableEq Strata] [DecidableLT Strata]

section Computation

variable [WellFoundedLT Strata] [PartialOrder α] [OrderBot α] [DecidableEq α] [Finite α]
variable [Fintype Rel] [Fintype κ]

/-- The values of the stratum `k`, computed by iteration over the values of the lower strata. -/
private def iterateStratum (s : Stratification Rel Strata) (Φ : System Rel κ α)
    [∀ k outer, (Φ.restrict (s · = k) outer).Monotone] :
    (k : Strata) → Environment {X // s X = k} κ α :=
  wellFounded_lt.fix fun k lower ↦
    (Φ.restrict (s · = k) fun Z ↦ if h : s Z < k then lower (s Z) h ⟨Z, rfl⟩ else ⊥).iterateLfp

/-- Compute the stratified model by iterating each stratum from `⊥`, in order. It agrees with
`model` by `iterateModel_eq_model`. -/
@[no_expose] def iterateModel (s : Stratification Rel Strata) (Φ : System Rel κ α)
    [∀ k outer, (Φ.restrict (s · = k) outer).Monotone] : Environment Rel κ α :=
  fun X ↦ iterateStratum s Φ (s X) ⟨X, rfl⟩

end Computation

variable [CompleteLattice α]
variable {s : Stratification Rel Strata} {Φ : System Rel κ α}

/-- If the strata below `k` have a stratum-least fixed point `low` and the stratum `k` is
monotone over it, then gluing `low` to the least fixed point of the stratum gives the
stratum-least fixed point of the strata up to `k`. -/
theorem isStratumLeast_glue [DecidableLE Strata] (valid : s.validFor Φ) {k : Strata}
    {low : Environment {X // s X < k} κ α}
    (hlow : (Φ.restrict (s · < k) ⊥).IsStratumLeast (fun X ↦ s X.val) low)
    [(Φ.restrict (s · = k) (low.extend ⊥)).Monotone] :
    (Φ.restrict (s · ≤ k) ⊥).IsStratumLeast (fun X ↦ s X.val)
      (glue low (Φ.restrict (s · = k) (low.extend ⊥)).lfp) := by
  set top := (Φ.restrict (s · = k) (low.extend ⊥)).lfp with htop
  have gLow (Z : Rel) (hZ : s Z < k) : glue low top ⟨Z, hZ.le⟩ = low ⟨Z, hZ⟩ := dite_eq_left hZ
  have gTop (Z : Rel) (hZ : s Z = k) : glue low top ⟨Z, hZ.le⟩ = top ⟨Z, hZ⟩ :=
    dite_eq_right hZ.not_lt
  refine ⟨funext fun ⟨X, hX⟩ ↦ ?_, fun e he ⟨X, hX⟩ agree ↦ ?_⟩
  · rw [System.ico_restrict]
    rcases hX.lt_or_eq with hlt | heq
    · rw [gLow X hlt, ← congrFun hlow.1 ⟨X, hlt⟩, System.ico_restrict]
      refine Formula.eval_congr fun Z hZ ↦ ?_
      have hZk : s Z < k := (valid Z X hZ).trans_lt hlt
      rw [Environment.extend_of_pos (p := (s · ≤ k)) _ _ hZk.le,
        Environment.extend_of_pos (p := (s · < k)) _ _ hZk, gLow Z hZk]
    · rw [gTop X heq, htop,
        ← congrFun (System.isFixedPt_lfp (Φ.restrict (s · = k) (low.extend ⊥))) ⟨X, heq⟩,
        System.ico_restrict, ← htop]
      refine Formula.eval_congr fun Z hZ ↦ ?_
      have hZk : s Z ≤ k := heq ▸ valid Z X hZ
      rw [Environment.extend_of_pos (p := (s · ≤ k)) _ _ hZk]
      rcases hZk.lt_or_eq with h | h
      · rw [gLow Z h, Environment.extend_of_neg (p := (s · = k)) _ _ h.ne,
          Environment.extend_of_pos (p := (s · < k)) _ _ h]
      · rw [gTop Z h, Environment.extend_of_pos (p := (s · = k)) _ _ h]
  · -- The values of `e` below `k` solve the lower system.
    have eLow : (Φ.restrict (s · < k) ⊥).ico (fun Z ↦ e ⟨Z.val, Z.property.le⟩) =
        fun Z ↦ e ⟨Z.val, Z.property.le⟩ := by
      funext ⟨Y, hY⟩
      rw [System.ico_restrict, ← congrFun he ⟨Y, hY.le⟩, System.ico_restrict]
      refine Formula.eval_congr fun Z hZ ↦ ?_
      have hZk : s Z < k := (valid Z Y hZ).trans_lt hY
      rw [Environment.extend_of_pos (p := (s · < k)) _ _ hZk,
        Environment.extend_of_pos (p := (s · ≤ k)) _ _ hZk.le]
    rcases hX.lt_or_eq with hlt | heq
    · rw [gLow X hlt]
      refine hlow.2 _ eLow ⟨X, hlt⟩ fun ⟨Z, hZk⟩ hZ ↦ ?_
      exact (gLow Z hZk).symm.trans (agree ⟨Z, hZk.le⟩ hZ)
    · rw [gTop X heq]
      -- `e` agrees with `low` below `k`, so its values on stratum `k` solve the same system.
      have same (Z : Rel) (hZ : s Z < k) : low ⟨Z, hZ⟩ = e ⟨Z, hZ.le⟩ :=
        (gLow Z hZ).symm.trans (agree ⟨Z, hZ.le⟩ (heq ▸ hZ))
      have eTop : (Φ.restrict (s · = k) (low.extend ⊥)).ico (fun Z ↦ e ⟨Z.val, Z.property.le⟩) =
          fun Z ↦ e ⟨Z.val, Z.property.le⟩ := by
        funext ⟨Y, hY⟩
        rw [System.ico_restrict, ← congrFun he ⟨Y, hY.le⟩, System.ico_restrict]
        refine Formula.eval_congr fun Z hZ ↦ ?_
        have hZk : s Z ≤ k := hY ▸ valid Z Y hZ
        rw [Environment.extend_of_pos (p := (s · ≤ k)) _ _ hZk]
        rcases hZk.lt_or_eq with h | h
        · rw [Environment.extend_of_neg (p := (s · = k)) _ _ h.ne,
            Environment.extend_of_pos (p := (s · < k)) _ _ h, same Z h]
        · rw [Environment.extend_of_pos (p := (s · = k)) _ _ h]
      have le : (Φ.restrict (s · = k) (low.extend ⊥)).lfp ≤ fun Z ↦ e ⟨Z.val, Z.property.le⟩ :=
        OrderHom.lfp_le_fixed ⟨_, System.monotone _⟩ eTop
      exact le ⟨X, heq⟩

section Model

variable [WellFoundedLT Strata]
variable [∀ k outer, (Φ.restrict (s · = k) outer).Monotone]

/-- The values of the stratum `k` in the stratified model, computed from the lower strata. -/
private noncomputable def stratumModel (s : Stratification Rel Strata) (Φ : System Rel κ α)
    [∀ k outer, (Φ.restrict (s · = k) outer).Monotone] :
    (k : Strata) → Environment {X // s X = k} κ α :=
  wellFounded_lt.fix fun k lower ↦
    (Φ.restrict (s · = k) fun Z ↦ if h : s Z < k then lower (s Z) h ⟨Z, rfl⟩ else ⊥).lfp

/-- The stratified model: evaluate the strata in order, each as a least fixed point over the
values of the lower ones. -/
@[no_expose] noncomputable def model (s : Stratification Rel Strata) (Φ : System Rel κ α)
    [∀ k outer, (Φ.restrict (s · = k) outer).Monotone] : Environment Rel κ α :=
  fun X ↦ stratumModel s Φ (s X) ⟨X, rfl⟩

/-- On stratum `k` the model is the least fixed point of that stratum, over the model of the
lower strata. -/
theorem model_eq_lfp_stratum {k : Strata} {X : Rel} (hX : s X = k) :
    model s Φ X = (Φ.restrict (s · = k)
      (Environment.extend (p := (s · < k)) (fun Z ↦ model s Φ Z.val) ⊥)).lfp ⟨X, hX⟩ := by
  subst hX
  unfold model stratumModel
  rw [WellFounded.fix_eq]
  rfl

/-- The stratified model is the stratum-least fixed point of the system. -/
theorem isStratumLeast_model (valid : s.validFor Φ) : Φ.IsStratumLeast s (model s Φ) := by
  let outer (k : Strata) : Environment Rel κ α :=
    Environment.extend (p := (s · < k)) (fun Z ↦ model s Φ Z.val) ⊥
  -- A formula of stratum `k` reads stratum `k` and the lower strata of the model.
  have split (k : Strata) (Y : Rel) (hY : s Y = k) (e : Environment Rel κ α)
      (same : ∀ Z, s Z < k → model s Φ Z = e Z) :
      (Φ.restrict (s · = k) (outer k)).ico (fun Z ↦ e Z.val) ⟨Y, hY⟩ = (Φ Y).eval e := by
    subst hY
    rw [System.ico_restrict]
    refine Formula.eval_congr fun Z hZ ↦ ?_
    rcases (valid Z Y hZ).lt_or_eq with h | h
    · rw [Environment.extend_of_neg (p := (s · = s Y)) _ _ h.ne]
      simp only [outer]
      rw [Environment.extend_of_pos (p := (s · < s Y)) _ _ h, same Z h]
    · rw [Environment.extend_of_pos (p := (s · = s Y)) _ _ h]
  refine ⟨funext fun X ↦ ?_, fun e he X same ↦ ?_⟩
  · have values : (fun Z : {Z // s Z = s X} ↦ model s Φ Z.val) =
        (Φ.restrict (s · = s X) (outer (s X))).lfp :=
      funext fun Z ↦ model_eq_lfp_stratum Z.property
    calc Φ.ico (model s Φ) X
        = (Φ.restrict (s · = s X) (outer (s X))).ico (fun Z ↦ model s Φ Z.val) ⟨X, rfl⟩ :=
          (split _ X rfl _ fun _ _ ↦ rfl).symm
      _ = model s Φ X := by
          rw [values, (System.isFixedPt_lfp _).eq]
          exact (model_eq_lfp_stratum rfl).symm
  · have fixed : (Φ.restrict (s · = s X) (outer (s X))).ico (fun Z ↦ e Z.val) =
        fun Z ↦ e Z.val := by
      funext ⟨Y, hY⟩
      exact (split _ Y hY e same).trans (congrFun he Y)
    rw [model_eq_lfp_stratum rfl]
    have le : (Φ.restrict (s · = s X) (outer (s X))).lfp ≤ fun Z ↦ e Z.val :=
      OrderHom.lfp_le_fixed ⟨_, System.monotone _⟩ fixed
    exact le ⟨X, rfl⟩

/-- If the system has a least fixed point, the stratified model is it. -/
theorem model_eq_of_isLeast (valid : s.validFor Φ) {m : Environment Rel κ α}
    (hm : IsLeast (Function.fixedPoints Φ.ico) m) : model s Φ = m := by
  have least := isStratumLeast_model valid
  have m_le : m ≤ model s Φ := hm.2 least.1
  -- Going up the strata, `m` and the model agree below, so the model is at most `m`.
  have le_m (k : Strata) : ∀ X, s X = k → model s Φ X ≤ m X := by
    induction k using WellFoundedLT.induction with
    | _ k ih =>
      intro X hX
      exact least.2 m hm.1 X fun Z hZ ↦ le_antisymm (ih (s Z) (hX ▸ hZ) Z rfl) (m_le Z)
  exact le_antisymm (fun X ↦ le_m (s X) X rfl) m_le

/-- For a monotone system, the stratified model is the least fixed point. -/
theorem model_eq_lfp (valid : s.validFor Φ) [Φ.Monotone] : model s Φ = Φ.lfp :=
  model_eq_of_isLeast valid
    ⟨System.isFixedPt_lfp Φ, fun _ he ↦ OrderHom.lfp_le_fixed ⟨_, Φ.monotone⟩ he⟩

/-- The computed model is the stratified model. -/
theorem iterateModel_eq_model [Fintype Rel] [Fintype κ] [DecidableEq α] [Finite α] :
    iterateModel s Φ = model s Φ := by
  have same (k : Strata) : iterateStratum s Φ k = stratumModel s Φ k := by
    induction k using WellFoundedLT.induction with
    | _ k ih =>
      unfold iterateStratum stratumModel
      rw [WellFounded.fix_eq, WellFounded.fix_eq, System.iterateLfp_eq_lfp]
      congr 2
      funext Z
      split
      next h => exact congrFun (ih (s Z) h) ⟨Z, rfl⟩
      next => rfl
  exact funext fun X ↦ congrFun (same (s X)) ⟨X, rfl⟩

end Model

end Stratification

end LFPL
