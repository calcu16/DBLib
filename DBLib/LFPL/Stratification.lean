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
least fixed point, as a monotone system does, this model is it. The model also does not depend on
which valid stratification with monotone strata is chosen.

Key declarations:

* `LFPL.Stratification.validFor`
* `LFPL.System.restrict` and `LFPL.System.monotone_restrict_of_imp`
* `LFPL.System.IsStratumLeast` and `LFPL.System.IsStratumLeast.eq_of_refines`
* `LFPL.Stratification.isStratumLeast_glue`
* `LFPL.Stratification.model`, `LFPL.Stratification.isStratumLeast_model` and
  `LFPL.Stratification.model_eq_of_isLeast`
* `LFPL.Stratification.model_eq_of_isStratumLeast` and `LFPL.Stratification.model_agree`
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
theorem eval_congr {env env' : Environment Rel κ α} :
    {φ : Formula Rel κ α} → (h : ∀ X ∈ φ.vars, env X = env' X) → φ.eval env = φ.eval env'
| .var _, h => h _ rfl
| .op _ _, h =>
  congrArg _ (funext fun _ ↦
    eval_congr fun _ hX ↦
      h _ (Set.mem_iUnion.2 ⟨_, hX⟩))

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
    (env : Environment {X // p X} κ α) :
    (φ : Formula Rel κ α) → (φ.restrict p outer).eval env = φ.eval (env.extend outer)
| .var _ => apply_dite (Formula.eval env) ..
| .op _ _ => congrArg _ (funext fun _ ↦ eval_restrict ..)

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

/-- Any subset of a monotone set of variables is monotone, with the same values outside: if the
restriction to `p` is monotone and `q` implies `p`, then the restriction to `q` is monotone. -/
theorem monotone_restrict_of_imp [Preorder α] {Φ : System Rel κ α} {p q : Rel → Prop}
    [DecidablePred p] [DecidablePred q]
    (sub : ∀ X, q X → p X) (outer : Environment Rel κ α) [(Φ.restrict p outer).Monotone] :
    (Φ.restrict q outer).Monotone :=
  let widen (c : Environment {X // q X} κ α) : Environment {X // p X} κ α :=
    fun Z ↦ c.extend outer Z.val
  have ico (c : Environment {X // q X} κ α) (Y : {X // q X}) :
      (Φ.restrict q outer).ico c Y =
        (Φ.restrict p outer).ico (widen c) ⟨Y.val, sub _ Y.property⟩ :=
    (System.ico_restrict ..).trans <| (Formula.eval_congr fun Z _ ↦
      if h : p Z then (Environment.extend_of_pos (p := p) (widen c) _ h).symm
      else (Environment.extend_of_neg (p := q) _ _ fun hZ ↦ h (sub _ hZ)).trans
        (Environment.extend_of_neg (p := p) _ _ h).symm).trans
      (System.ico_restrict Φ p outer (widen c) ⟨Y.val, _⟩).symm
  ⟨fun a b hab Y ↦
    have wide : widen a ≤ widen b := fun Z ↦
      if h : q Z.val then
        (Environment.extend_of_pos (p := q) a _ h).trans_le <|
          (hab ⟨_, h⟩).trans_eq (Environment.extend_of_pos (p := q) b _ h).symm
      else
        ((Environment.extend_of_neg (p := q) a _ h).trans
          (Environment.extend_of_neg (p := q) b _ h).symm).le
    (ico a Y).trans_le <|
      (System.monotone (Φ.restrict p outer) wide _).trans_eq (ico b Y).symm⟩

/-- `m` is a fixed point that is least stratum by stratum: it is at most any other fixed point at
a variable, provided the two agree on all lower strata. -/
def IsStratumLeast [Preorder α] [LT Strata] (Φ : System Rel κ α)
    (s : Stratification Rel Strata) (m : Environment Rel κ α) : Prop :=
  m ∈ Φ.fixedPoints ∧ ∀ e ∈ Φ.fixedPoints, ∀ X, (∀ Z, s Z < s X → m Z = e Z) → m X ≤ e X

/-- If every order between strata in `s` also holds in `t`, then stratum-least fixed points for
`s` and for `t` are equal. -/
theorem IsStratumLeast.eq_of_refines [PartialOrder α] {S T : Type _} [Preorder S]
    [PartialOrder T] [WellFoundedLT S] [WellFoundedLT T] {Φ : System Rel κ α}
    {s : Stratification Rel S} {t : Stratification Rel T} (refines : ∀ X Y, s X ≤ s Y → t X ≤ t Y)
    {m n : Environment Rel κ α} (hm : Φ.IsStratumLeast s m) (hn : Φ.IsStratumLeast t n) :
    m = n := by
  have main (j : T) : ∀ X, t X = j → m X = n X := by
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      have n_le (X : Rel) (hX : t X = j) : n X ≤ m X :=
        hn.2 m hm.1 X fun _ hZ ↦ (ih _ (hX ▸ hZ) _ rfl).symm
      intro X hX
      induction hk : s X using WellFoundedLT.induction generalizing X with
      | _ k ihk =>
        refine le_antisymm (hm.2 n hn.1 X fun Z hZ ↦ ?_) (n_le X hX)
        rcases ((refines _ _ hZ.le).trans_eq hX).lt_or_eq with ht | ht
        · exact ih _ ht _ rfl
        · exact ihk _ (hk ▸ hZ) _ ht rfl
  exact funext fun _ ↦ main _ _ rfl

/-- There is at most one stratum-least fixed point over well-founded strata. -/
theorem IsStratumLeast.unique [PartialOrder α] [PartialOrder Strata] [WellFoundedLT Strata]
    {Φ : System Rel κ α} {s : Stratification Rel Strata} {m m' : Environment Rel κ α}
    (h : Φ.IsStratumLeast s m) (h' : Φ.IsStratumLeast s m') : m = m' :=
  h.eq_of_refines (fun _ _ le ↦ le) h'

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

/-- The recursion equation for `iterateStratum`. -/
private theorem iterateStratum_eq (s : Stratification Rel Strata) (Φ : System Rel κ α)
    [∀ k outer, (Φ.restrict (s · = k) outer).Monotone] (k : Strata) :
    iterateStratum s Φ k = (Φ.restrict (s · = k) fun Z ↦
      if _ : s Z < k then iterateStratum s Φ (s Z) ⟨Z, rfl⟩ else ⊥).iterateLfp :=
  WellFounded.fix_eq _ _ _

end Computation

variable [CompleteLattice α]
variable {s : Stratification Rel Strata} {Φ : System Rel κ α}

omit [DecidableEq Strata] [DecidableLT Strata] [CompleteLattice α] in
/-- Restrictions of a valid system agree at `Y` when their environments agree up to its
stratum. -/
private theorem ico_restrict_congr (valid : s.validFor Φ) {p q : Rel → Prop} [DecidablePred p]
    [DecidablePred q] {outer outer' : Environment Rel κ α} {env : Environment {X // p X} κ α}
    {env' : Environment {X // q X} κ α} {Y : Rel} (hp : p Y) (hq : q Y)
    (h : ∀ Z, s Z ≤ s Y → env.extend outer Z = env'.extend outer' Z) :
    (Φ.restrict p outer).ico env ⟨Y, hp⟩ = (Φ.restrict q outer').ico env' ⟨Y, hq⟩ :=
  (System.ico_restrict ..).trans <|
    (Formula.eval_congr fun _ hZ ↦ h _ (valid _ _ hZ)).trans
      (System.ico_restrict Φ q outer' env' ⟨_, hq⟩).symm

/-- The values below `k` of an environment for the strata up to `k`. -/
private def below {k : Strata} (e : Environment {X // s X ≤ k} κ α) :
    Environment {X // s X < k} κ α :=
  fun Z ↦ e ⟨Z.val, Z.property.le⟩

/-- The values on stratum `k` of an environment for the strata up to `k`. -/
private def level {k : Strata} (e : Environment {X // s X ≤ k} κ α) :
    Environment {X // s X = k} κ α :=
  fun Z ↦ e ⟨Z.val, Z.property.le⟩

/-- A fixed point up to stratum `k` is a fixed point below `k` together with a fixed point of
stratum `k` over it. -/
private theorem mem_fixedPoints_iff [DecidableLE Strata] (valid : s.validFor Φ) {k : Strata}
    (e : Environment {X // s X ≤ k} κ α) :
    e ∈ (Φ.restrict (s · ≤ k) ⊥).fixedPoints ↔
      below e ∈ (Φ.restrict (s · < k) ⊥).fixedPoints ∧
        level e ∈ (Φ.restrict (s · = k) ((below e).extend ⊥)).fixedPoints :=
  have low (Y : {X // s X < k}) : (Φ.restrict (s · < k) ⊥).ico (below e) Y =
      (Φ.restrict (s · ≤ k) ⊥).ico e ⟨Y.val, Y.property.le⟩ :=
    ico_restrict_congr valid _ _ fun Z hZ ↦
      have hZk : s Z < k := hZ.trans_lt Y.property
      Environment.extend_of_pos (p := (s · < k)) _ _ hZk ▸
      Environment.extend_of_pos (p := (s · ≤ k)) _ _ hZk.le ▸
      rfl
  have top (Y : {X // s X = k}) :
      (Φ.restrict (s · = k) ((below e).extend ⊥)).ico (level e) Y =
        (Φ.restrict (s · ≤ k) ⊥).ico e ⟨Y.val, Y.property.le⟩ :=
    ico_restrict_congr valid _ _ fun Z hZ ↦
      have hZk : s Z ≤ k := hZ.trans_eq Y.property
      Environment.extend_of_pos (p := (s · ≤ k)) _ _ hZk ▸
      match hZk.lt_or_eq with
      | .inl h =>
        Environment.extend_of_neg (p := (s · = k)) _ _ h.ne ▸
        Environment.extend_of_pos (p := (s · < k)) _ _ h ▸
        rfl
      | .inr h =>
        Environment.extend_of_pos (p := (s · = k)) _ _ h ▸ rfl
  ⟨fun he ↦ ⟨funext fun _ ↦ (low _).trans (congrFun he _),
    funext fun _ ↦ (top _).trans (congrFun he _)⟩, fun ⟨hl, ht⟩ ↦ funext fun ⟨_, hX⟩ ↦
      match  hX.lt_or_eq with
      | .inl h => (low ⟨_, h⟩).symm.trans (congrFun hl _)
      | .inr h => (top ⟨_, h⟩).symm.trans (congrFun ht _)⟩

/-- If the strata below `k` have a stratum-least fixed point `low` and the stratum `k` is
monotone over it, then gluing `low` to the least fixed point of the stratum gives the
stratum-least fixed point of the strata up to `k`. -/
theorem isStratumLeast_glue [DecidableLE Strata] (valid : s.validFor Φ) {k : Strata}
    {low : Environment {X // s X < k} κ α}
    (hlow : (Φ.restrict (s · < k) ⊥).IsStratumLeast (fun X ↦ s X.val) low)
    [(Φ.restrict (s · = k) (low.extend ⊥)).Monotone] :
    (Φ.restrict (s · ≤ k) ⊥).IsStratumLeast (fun X ↦ s X.val)
      (glue low (Φ.restrict (s · = k) (low.extend ⊥)).lfp) :=
  let top := (Φ.restrict (s · = k) (low.extend ⊥)).lfp
  have hBelow : below (glue low top) = low := funext fun Z ↦ dite_eq_left Z.property
  have hLevel : level (glue low top) = top := funext fun Z ↦ dite_eq_right Z.property.not_lt
  have fixed : glue low top ∈ (Φ.restrict (s · ≤ k) ⊥).fixedPoints :=
    (mem_fixedPoints_iff valid _).2 <|
      hBelow.symm ▸ hLevel.symm ▸ ⟨hlow.1, System.isFixedPt_lfp _⟩
  ⟨fixed, fun e he ⟨X, hX⟩ agree ↦
    have ⟨eLow, eTop⟩ := (mem_fixedPoints_iff valid e).1 he
    match hX.lt_or_eq with
    | .inl hlt =>
      (congrFun hBelow ⟨_, hlt⟩).trans_le <| hlow.2 _ eLow ⟨_, hlt⟩ fun Z hZ ↦
        (congrFun hBelow _).symm.trans (agree ⟨Z.val, Z.property.le⟩ hZ)
    | .inr heq =>
      -- `e` agrees with `low` below `k`, so its values on stratum `k` solve the same system.
      have same : below e = low := funext fun Z ↦
        (agree ⟨Z.val, Z.property.le⟩ (heq ▸ Z.property)).symm.trans (congrFun hBelow _)
      have le : top ≤ level e := System.lfp_le_of_mem (same ▸ eTop)
      (congrFun hLevel ⟨X, heq⟩).trans_le (le ⟨X, heq⟩)⟩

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
  fun X ↦ stratumModel _ Φ (s X) ⟨_, rfl⟩

/-- The recursion equation for `stratumModel`. -/
private theorem stratumModel_eq (k : Strata) :
    stratumModel s Φ k = (Φ.restrict (s · = k) fun Z ↦
      if _ : s Z < k then stratumModel s Φ (s Z) ⟨Z, rfl⟩ else ⊥).lfp :=
  WellFounded.fix_eq _ _ _

/-- On stratum `k` the model is the least fixed point of that stratum, over the model of the
lower strata. -/
theorem model_eq_lfp_stratum {k : Strata} {X : Rel} (hX : s X = k) :
    model s Φ X = (Φ.restrict (s · = k)
      (Environment.extend (p := (s · < k)) (fun Z ↦ model s Φ Z.val) ⊥)).lfp ⟨X, hX⟩ :=
  hX ▸ congrFun (stratumModel_eq (s X)) _

omit [DecidableLT Strata] [WellFoundedLT Strata] [CompleteLattice α]
    [∀ k outer, (Φ.restrict (s · = k) outer).Monotone] in
/-- Over lower values taken from `e`, `e` solves stratum `k` exactly when it solves each formula
of that stratum. -/
private theorem mem_fixedPoints_level_iff (valid : s.validFor Φ) {k : Strata}
    {outer e : Environment Rel κ α} (lower : ∀ Z, s Z < k → outer Z = e Z) :
    (fun Z : {Z // s Z = k} ↦ e Z.val) ∈ (Φ.restrict (s · = k) outer).fixedPoints ↔
      ∀ Y, s Y = k → (Φ Y).eval e = e Y :=
  have ico (Y : Rel) (hY : s Y = k) :
      (Φ.restrict (s · = k) outer).ico (fun Z ↦ e Z.val) ⟨Y, hY⟩ = (Φ Y).eval e :=
    (System.ico_restrict ..).trans <| Formula.eval_congr fun _ hZ ↦
      match ((valid _ _ hZ).trans_eq hY).lt_or_eq with
      | .inl h => (Environment.extend_of_neg (p := (s · = k)) _ _ h.ne).trans (lower _ h)
      | .inr h => Environment.extend_of_pos (p := (s · = k)) _ _ h
  ⟨fun fixed _ hY ↦ (ico _ _).symm.trans (congrFun fixed ⟨_, hY⟩),
    fun solves ↦ funext fun ⟨_, hY⟩ ↦ (ico _ _).trans (solves _ hY)⟩

/-- The stratified model is the stratum-least fixed point of the system. -/
theorem isStratumLeast_model (valid : s.validFor Φ) : Φ.IsStratumLeast s (model s Φ) :=
  let outer (k : Strata) : Environment Rel κ α :=
    Environment.extend (p := (s · < k)) (fun Z ↦ model s Φ Z.val) ⊥
  have lower (k : Strata) (Z : Rel) (h : s Z < k) : outer k Z = model s Φ Z :=
    Environment.extend_of_pos (p := (s · < k)) _ _ h
  have level (k : Strata) :
      (Φ.restrict (s · = k) (outer k)).lfp = fun Z ↦ model s Φ Z.val :=
    funext fun Z ↦ (model_eq_lfp_stratum Z.property).symm
  ⟨funext fun _ ↦
    (mem_fixedPoints_level_iff valid (lower (s _))).1
      (level (s _) ▸ System.isFixedPt_lfp _) _ rfl,
  fun e he _ same ↦
    have fixed := (mem_fixedPoints_level_iff (e := e) valid fun _ h ↦
      (lower (s _) _ h).trans (same _ h)).2 fun _ _ ↦ congrFun he _
    (congrFun (level (s _)) ⟨_, rfl⟩).symm.trans_le (System.lfp_le_of_mem fixed ⟨_, rfl⟩)⟩

/-- If the system has a least fixed point, the stratified model is it. -/
theorem model_eq_of_isLeast (valid : s.validFor Φ) {m : Environment Rel κ α}
    (hm : IsLeast Φ.fixedPoints m) : model s Φ = m :=
  have least := isStratumLeast_model valid
  have m_le : m ≤ model s Φ := hm.2 least.1
  -- Going up the strata, `m` and the model agree below, so the model is at most `m`.
  have le_m (X : Rel) : model s Φ X ≤ m X := by
    induction hX : s X using WellFoundedLT.induction generalizing X with
    | _ k ih =>
      exact least.2 m hm.1 _ fun _ hZ ↦ le_antisymm (ih (s _) (hX ▸ hZ) _ rfl) (m_le _)
  le_antisymm le_m m_le

/-- For a monotone system, the stratified model is the least fixed point. -/
theorem model_eq_lfp (valid : s.validFor Φ) [Φ.Monotone] : model s Φ = Φ.lfp :=
  model_eq_of_isLeast valid (System.isLeast_lfp Φ)

/-- The computed model is the stratified model. -/
theorem iterateModel_eq_model [Fintype Rel] [Fintype κ] [DecidableEq α] [Finite α] :
    iterateModel s Φ = model s Φ :=
  have same (k : Strata) : iterateStratum s Φ k = stratumModel s Φ k := by
    induction k using WellFoundedLT.induction with
    | _ k ih =>
      rw [iterateStratum_eq, stratumModel_eq, System.iterateLfp_eq_lfp]
      -- The two recursions read the same values of the lower strata.
      congr 2
      exact funext fun _ ↦ dite_congr rfl (fun h ↦ congrFun (ih (s _) h) _) fun _ ↦ rfl
  funext fun _ ↦ congrFun (same (s _)) ⟨_, rfl⟩

end Model

section Agreement

variable {S T : Type _} [PartialOrder S] [PartialOrder T] [DecidableEq S] [DecidableEq T]
variable [DecidableLT S] [DecidableLT T]
variable {s : Stratification Rel S} {t : Stratification Rel T} {Φ : System Rel κ α}

variable [WellFoundedLT S] [WellFoundedLT T]

omit [DecidableEq T] [DecidableLT T] in
/-- A stratum-least fixed point for one valid stratification is the model of any other whose
strata are monotone. The strata of the first need not be monotone. -/
theorem model_eq_of_isStratumLeast [∀ k outer, (Φ.restrict (s · = k) outer).Monotone]
    (vs : s.validFor Φ) (vt : t.validFor Φ) {n : Environment Rel κ α}
    (hn : Φ.IsStratumLeast t n) : model s Φ = n := by
  classical
  -- The pair of strata refines both stratifications.
  have mono (j : S × T) (outer : Environment Rel κ α) :
      (Φ.restrict (fun X ↦ (s X, t X) = j) outer).Monotone :=
    System.monotone_restrict_of_imp (p := (s · = j.1)) (fun _ h ↦ congrArg Prod.fst h) outer
  have vu : validFor (fun X ↦ (s X, t X)) Φ := fun X Y h ↦ ⟨vs X Y h, vt X Y h⟩
  have least := isStratumLeast_model vu
  exact (least.eq_of_refines (s := fun X ↦ (s X, t X)) (fun _ _ h ↦ (Prod.le_def.1 h).1)
    (isStratumLeast_model vs)).symm.trans
    (least.eq_of_refines (s := fun X ↦ (s X, t X)) (fun _ _ h ↦ (Prod.le_def.1 h).2) hn)

/-- The stratified model does not depend on the stratification: any two valid stratifications with
monotone strata give the same one. -/
theorem model_agree [∀ k outer, (Φ.restrict (s · = k) outer).Monotone]
    [∀ k outer, (Φ.restrict (t · = k) outer).Monotone] (vs : s.validFor Φ) (vt : t.validFor Φ) :
    model s Φ = model t Φ :=
  model_eq_of_isStratumLeast vs vt (isStratumLeast_model vt)

end Agreement

end Stratification

end LFPL
