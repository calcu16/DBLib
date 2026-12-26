import DBLib.LFPL.Basic

/-!
-/
namespace LFPL

abbrev Stratification (Rel : Type _) (Strata : Type _) : Type _ := Rel → Strata

variable {Rel : Type _} {Strata : Type _} [PartialOrder Strata]

def Formula.vars : Formula Rel κ α → Set Rel
| .var X => {X}
| .op _ args => ⋃ n, (args n).vars

def Stratification.validFor (s : Stratification Rel Strata) (Φ : System Rel κ α) : Prop :=
  ∀ X Y, X ∈ (Φ Y).vars → s X ≤ s Y



end LFPL
