module
public import FeasibleLowerBounds.TermRecursion

/-! The four structural recursors share the same cases. Every fixed VPV term is polynomial-time in every polynomial-time environment. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

local macro "certify% " r:ident : term => `(
  $r (motive_1 := fun _ => Number) (motive_2 := fun _ => StringTerm)
    (motive_3 := fun _ => Formula) (motive_4 := fun _ _ => Tuple)
    (fun i => by intro _ _ _ h; exact h.nums i)
    (by intro _ _ _ _ _; exact .const 0)
    (by intro _ _ _ _ _; exact .const 1)
    (fun _ _ a b => by intro _ _ _ h; exact unary_add.comp ((a h).prod (b h)))
    (fun _ _ a b => by intro _ _ _ h; exact unary_mul.comp ((a h).prod (b h)))
    (fun _ a => by intro _ _ _ h; exact unary_sub.comp ((a h).prod (.const 1)))
    (fun _ a => by intro _ _ _ h; exact binary_size.comp (a h))
    (fun _ _ a b => by intro _ _ _ h; exact different (a h) (b h))
    (fun t p _ hp hσ => by intro _ _ _ h; exact least (hσ h) t p hp)
    (fun i => by intro _ _ _ h; exact h.strs i)
    (fun t p _ hp hσ => by intro _ _ _ h; exact comprehension (hσ h) t p hp)
    (fun g u t _ _ hg hu hn hσ => by intro _ _ _ h; exact recursion g u t (hσ h) (hn h) hg hu)
    (fun _ _ a b => by intro _ _ _ h; exact Test.numEq (a h) (b h))
    (fun _ _ a b => by intro _ _ _ h; exact Test.strEq (a h) (b h))
    (fun _ _ a b => by intro _ _ _ h; exact Test.le (a h) (b h))
    (fun _ _ a b => by intro _ _ _ h; exact Test.bit (a h) (b h))
    (fun _ a => by intro _ _ _ h; exact (a h).neg)
    (fun _ _ a b => by intro _ _ _ h; exact (a h).conj (b h))
    (fun _ _ a b => by intro _ _ _ h; exact (a h).disj (b h))
    (fun _ _ a b => by intro _ _ _ h; exact (a h).imp (b h))
    (by intro _ _ _ _ _; constructor <;> intro i <;> cases i)
    (fun _ _ a b => by intro _ _ _ h; exact (b h).consN (a h))
    (fun _ _ a b => by intro _ _ _ h; exact (b h).consS (a h)))

theorem number (t : LFPNumTerm Γ) : Number t := (certify% LFPNumTerm.rec) t
theorem string (t : LFPStrTerm Γ) : StringTerm t := (certify% LFPStrTerm.rec) t
theorem formula (p : OpenFormula Γ) : Formula p := (certify% OpenFormula.rec) p
theorem tuple (ts : TermEnv Γ Δ) : Tuple ts := (certify% TermEnv.rec) ts

end
end FeasibleLowerBounds.TermTime
