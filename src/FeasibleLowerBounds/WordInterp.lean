module
public import FeasibleLowerBounds.Erasure

/-! Interpret VPV by word programs and verify compilation of each term, tuple and open formula. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Erase
noncomputable section
variable {A : Ops.{0}} (L : Laws A)

include L in
theorem bound_tag (ρ : Context A Γ) (t : L2NumTerm Γ) :
    A.tag ((bound t).eval A (pack A ρ)) := by
  induction t with
  | zero => exact L.empty
  | one => exact L.unit
  | «var» i =>
    rw [bound,Expr.eval,entry]
    exact (show A.Index from ρ i).property
  | len i => exact L.marked _
  | add _ _ h g => exact L.plus h g
  | mul _ _ h g => exact L.times h g

def discrepancy (A : Ops.{0}) (X Y : A.W) :=
  Probe.find A different (pair X Y) (A.mark X)

def interp (L : Laws A) : LFPInterp where
  Num := A.Index
  Str := A.W
  zero := ⟨A.zero,L.empty⟩
  one := ⟨A.one,L.unit⟩
  add x y := ⟨A.add x.val y.val,L.plus x.property y.property⟩
  mul x y := ⟨A.mul x.val y.val,L.times x.property y.property⟩
  pd x := ⟨A.drop x.val,L.prior x.property⟩
  le x y := A.le x.val y.val
  len X := ⟨A.mark X,L.marked X⟩
  fSE X Y := ⟨discrepancy A X Y,(Probe.minimum different (pair X Y) L (L.marked X) L.empty).1⟩
  bit X i := A.bit X i.val
  compStrVal t p ρ := Probe.fill A (prop p) (pack A ρ) ((bound t).eval A (pack A ρ))
  minNumVal t p ρ := ⟨Probe.find A (prop p) (pack A ρ) ((bound t).eval A (pack A ρ)),
    (Probe.minimum (prop p) (pack A ρ) L (bound_tag L ρ t) L.empty).1⟩
  limRecVal G H t i ρ := A.loop (str G) (str H) (bound t) i.val (pack A ρ)

local notation "I" => interp L
abbrev carrier (L : Laws A) (x : (interp L).Num) := (show A.Index from x).val

theorem bound_spec (ρ : Context A Γ) (t : L2NumTerm Γ) :
    (bound t).eval A (pack A ρ) = carrier L (t.eval I ρ) := by
  induction t with
  | zero | one => rfl
  | «var» i => exact entry A ρ i
  | len i => exact congrArg A.mark (entry A ρ i)
  | add _ _ h g => exact congrArg₂ A.add h g
  | mul _ _ h g => exact congrArg₂ A.mul h g

theorem lt_iff (x y : (interp L).Num) :
    (I).lt x y ↔ A.lt (carrier L x) (carrier L y) :=
  and_congr Iff.rfl (not_congr ⟨congrArg (carrier L),Subtype.ext⟩)

mutual
theorem num_spec (ρ : Context A Γ) (x : LFPNumTerm Γ) :
    (num x).eval A (pack A ρ) = carrier L (x.eval I ρ) := by
  match x with
  | .zero | .one => rfl
  | .var i => exact entry A ρ i
  | .add a b => exact congrArg₂ A.add (num_spec ρ a) (num_spec ρ b)
  | .mul a b => exact congrArg₂ A.mul (num_spec ρ a) (num_spec ρ b)
  | .pd a => exact congrArg A.drop (num_spec ρ a)
  | .len X => exact congrArg A.mark (str_spec ρ X)
  | .fSE X Y =>
    rw [num,firstDiff,Expr.eval,pair_eval,Expr.eval,str_spec ρ X,str_spec ρ Y]
    rfl
  | .minNum t p σ =>
    rw [num,Expr.eval,tuple_spec ρ σ]
    rfl

theorem str_spec (ρ : Context A Γ) (X : LFPStrTerm Γ) :
    (str X).eval A (pack A ρ) = X.eval I ρ := by
  match X with
  | .svar i => exact entry A ρ i
  | .compStr t p σ =>
    rw [str,Expr.eval,tuple_spec ρ σ]
    rfl
  | .limRec G H t a σ =>
    rw [str,Expr.eval,tuple_spec ρ σ,num_spec ρ a]
    rfl

theorem tuple_spec {Δ : List Sort2} (ρ : Context A Γ) (σ : TermEnv Γ Δ) :
    (fun i => ((tuple σ) i).eval A (pack A ρ)) = pack A (σ.eval I ρ) := by
  match σ with
  | .nil => funext i; exact Fin.elim0 i
  | .consNum x xs =>
    exact (Probe.eval_push (A := A) (num x) (tuple xs) (pack A ρ)).trans
      (congrArg₂ push (num_spec ρ x) (tuple_spec ρ xs))
  | .consStr X xs =>
    exact (Probe.eval_push (A := A) (str X) (tuple xs) (pack A ρ)).trans
      (congrArg₂ push (str_spec ρ X) (tuple_spec ρ xs))
end


theorem prop_spec (ρ : Context A Γ) (p : OpenFormula Γ) :
    (prop p).holds A (pack A ρ) ↔ p.Realize I ρ := by
  match p with
  | .eqNum a b =>
    rw [prop,Test.holds,num_spec L,num_spec L]
    exact ⟨Subtype.ext,congrArg (carrier L)⟩
  | .eqStr X Y =>
    rw [prop,Test.holds,str_spec L,str_spec L]
    rfl
  | .leNum a b =>
    rw [prop,Test.holds,num_spec L,num_spec L]
    rfl
  | .bit X a =>
    rw [prop,Test.holds,str_spec L,num_spec L]
    rfl
  | .not a => exact not_congr (prop_spec ρ a)
  | .and a b => exact and_congr (prop_spec ρ a) (prop_spec ρ b)
  | .or a b => exact or_congr (prop_spec ρ a) (prop_spec ρ b)
  | .imp a b => exact imp_congr (prop_spec ρ a) (prop_spec ρ b)

end
end Erase

end Word

end Internal
end FeasibleLowerBounds
