module
public import FeasibleLowerBounds.Laws

/-! Soundness of the ground calculus in every VPV model. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Sub
variable (I : LFPInterp.{u}) (ρ : Env I.Num I.Str Γ) (σ : Sub Δ Γ)
def interpret : Env I.Num I.Str Δ :=
  ⟨fun {i} => match i with
    | .num => fun x => (σ.num x).eval I ρ
    | .str => fun x => (σ.str x).eval I ρ⟩
theorem matching : σ.Matches I ρ (σ.interpret I ρ) := ⟨fun _ => rfl,fun _ => rfl⟩
end Sub

namespace Ground
variable (I : LFPInterp.{u}) (ρ : Env I.Num I.Str Γ)

def atoms (p : F Γ) := p.Realize I ρ

theorem evaluate (p : F Γ) : holds (atoms I ρ) p ↔ p.Realize I ρ := by
  match p with
  | .not a => exact not_congr (evaluate a)
  | .and a b => exact and_congr (evaluate a) (evaluate b)
  | .or a b => exact or_congr (evaluate a) (evaluate b)
  | .imp a b => exact imp_congr (evaluate a) (evaluate b)
  | .eqNum _ _ | .eqStr _ _ | .leNum _ _ | .bit _ _ => rfl

theorem bi_iff (p q : F Γ) :
    (bi p q).Realize I ρ ↔ (p.Realize I ρ ↔ q.Realize I ρ) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem strict_iff (a b : N Γ) :
    (strict a b).Realize I ρ ↔ I.lt (a.eval I ρ) (b.eval I ρ) := Iff.rfl

theorem tuple_eq (x y : TermEnv Γ Δ) (h : (same x y).Realize I ρ) :
    x.eval I ρ = y.eval I ρ := by
  induction Δ with
  | nil => cases x; cases y; rfl
  | cons s Δ ih =>
    cases s <;> cases x <;> cases y <;>
      simp only [same,OpenFormula.Realize] at h <;>
      rw [TermEnv.eval,TermEnv.eval,h.1,ih _ _ h.2]

theorem equality_true {p : F Γ} (ha : Equality p) : p.Realize I ρ := by
  cases ha with
  | comp t φ x y =>
    intro h
    exact congrArg (I.compStrVal t φ) (tuple_eq I ρ x y h)
  | min t φ x y =>
    intro h
    exact congrArg (I.minNumVal t φ) (tuple_eq I ρ x y h)
  | recEq G H t a b x y =>
    intro h g
    exact congrArg₂ (I.limRecVal G H t) (show a.eval I ρ = b.eval I ρ from h) (tuple_eq I ρ x y g)
  | nrefl _ | srefl _ => rfl
  | _ =>
    simp only [bi,OpenFormula.Realize,LFPNumTerm.eval]
    grind

variable (M : VPVModel.{u}) (η : Context M Γ)
local notation "E" => M.toLFPInterp

theorem basic_true {p : F Γ} (ha : Basic p) : p.Realize E η := by
  cases ha with
  | b1 x => exact M.b1 _
  | b2 x y => exact M.b2 _ _
  | b3 x => exact M.b3 _
  | b4 x y => exact M.b4 _ _
  | b5 x => exact M.b5 _
  | b6 x y => exact M.b6 _ _
  | b7 x y => exact M.b7 _ _
  | b8 x y => exact M.b8 _ _
  | b9 x => exact M.b9 _
  | b10 x y => exact M.b10 _ _
  | b11 x y => exact (bi_iff _ _ _ _).mpr (M.b11 _ _)
  | pd0 => exact M.b12'
  | pd x => exact M.b12'' _
  | l1 X y => exact M.l1 _ _
  | l2 X y => exact M.l2 _ _
  | seLe X Y => exact M.fSE_le _ _
  | diff X Y => exact fun h k => M.fSE_diff _ _ h ((bi_iff _ _ _ _).mp k)
  | prior X Y z => exact fun h => (bi_iff _ _ _ _).mpr (M.fSE_minimal _ _ _ h)
  | ext X Y => exact M.se' _ _


theorem law_true {p : F Γ} (ha : Law p) : p.Realize E η := by
  cases ha with
  | logic h => exact equality_true _ _ h
  | base h => exact basic_true M _ h
  | comp σ t φ z =>
    have h := σ.matching E η
    rw [bi_iff,OpenFormula.Realize,LFPStrTerm.eval,h.tuple,OpenFormula.Realize,strict_iff,
      h.evalN,L2NumTerm.eval_toLFP,(h.pushN z).realize]
    exact M.compStr_bit _ _ _ _
  | upper σ t φ =>
    have h := σ.matching E η
    rw [OpenFormula.Realize,LFPNumTerm.eval,h.tuple,h.evalN,L2NumTerm.eval_toLFP]
    exact M.minNum_le _ _ _
  | witness σ t φ =>
    have h := σ.matching E η
    rw [OpenFormula.Realize,strict_iff,(h.pushN _).realize,LFPNumTerm.eval,h.tuple,h.evalN,
      L2NumTerm.eval_toLFP]
    exact M.minNum_sat _ _ _
  | first σ t φ z =>
    have h := σ.matching E η
    rw [OpenFormula.Realize,strict_iff,OpenFormula.Realize,(h.pushN z).realize,
      LFPNumTerm.eval,h.tuple]
    exact M.minNum_minimal _ _ _ _
  | init σ G H t =>
    have h := σ.matching E η
    rw [OpenFormula.Realize,LFPStrTerm.eval,h.tuple,h.evalS]
    exact M.limRec_zero _ _ _ _
  | step σ G H t k z =>
    have h := σ.matching E η
    rw [bi_iff,OpenFormula.Realize,LFPStrTerm.eval,OpenFormula.Realize,strict_iff,
      (h.pushN k).evalN,L2NumTerm.eval_toLFP,OpenFormula.Realize,((h.pushS _).pushN k).evalS,
      LFPStrTerm.eval,h.tuple]
    exact M.limRec_succ _ _ _ _ _ _

theorem sound {p : F Γ} (h : Provable p) : p.Realize E η :=
  (evaluate E η p).mp (Derives.sound h (atoms E η)
    fun a ha => (evaluate E η a).mpr (law_true M η ha))

end Ground

end Internal
end FeasibleLowerBounds
