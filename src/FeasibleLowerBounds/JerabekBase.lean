module
public import FeasibleLowerBounds.JerabekParameters

/-!
Extract the twelve basic arithmetic axioms and the required fragment of ordinary induction
from a model of the published sentences.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

variable {M : Type} [L.Structure M]

variable [M ⊨ Fragment]

macro "basic_instance " h:term : tactic => `(tactic|
  simpa only [Pred.equiv_iff,Pred.disj_iff,Pred.conj_iff,Pred.lt,Pred.neg,Pred.holds,
    Body.one,Body.two,Body.half,Body.at_zero,Body.at_succ,Body.at_plus,Body.at_times,
    Body.at_shift,Body.at_length,Body.at_smash] using! $h)

def elementary (M : Type) [L.Structure M] [M ⊨ Fragment] : Elementary M where
  s := succ
  az a := by basic_instance (instance_of .az ![a])
  asucc a b := by basic_instance (instance_of .add ![a,b])
  mz a := by basic_instance (instance_of .mz ![a])
  msucc a b := by basic_instance (instance_of .mul ![a,b])
  oz a := by basic_instance (instance_of .oz ![a])
  osucc a b := by basic_instance (instance_of .order ![b,a])
  ind := elementary_ind

theorem first (x : M) : shift x 0 = x := by basic_instance (instance_of .first ![x])

theorem digit (x i : M) : shift x i = succ (succ 0) * shift x (succ i) ∨
    shift x i = succ (succ (succ 0) * shift x (succ i)) := by
  basic_instance (instance_of .bit ![x,i])

theorem empty (M : Type) [L.Structure M] [M ⊨ Fragment] : length (0 : M) = 0 := by
  basic_instance (instance_of .empty (Fin.elim0 : Vec M 0))

theorem more {x : M} (hx : x ≠ 0) : length x = succ (length (shift x (succ 0))) := by
  revert hx
  basic_instance (instance_of .more ![x])

theorem unit (M : Type) [L.Structure M] [M ⊨ Fragment] : smash (0 : M) (succ 0) = succ 0 := by
  basic_instance (instance_of .unit (Fin.elim0 : Vec M 0))

theorem smash_laws (y x : M) : x ≠ 0 →
    smash x (succ 0) = succ (succ 0) * smash (shift x (succ 0)) (succ 0) ∧
    smash y x = smash y (succ 0) * smash y (shift x (succ 0)) := by
  basic_instance (instance_of .smash ![x,y])

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
