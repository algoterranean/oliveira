module
public import CslibFrontier.Logics.BoundedArithmetic.VPV

/-! Simultaneous substitution for Cook and Nguyen's two-sorted FP language. Works in arbitrary interpretations. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


structure Sub (Γ Δ : List Sort2) where
  num : ScopedVar Γ .num → LFPNumTerm Δ
  str : ScopedVar Γ .str → LFPStrTerm Δ

namespace Sub

def lift (r : ∀ {s}, ScopedVar Γ s → ScopedVar Δ s) : Sub Γ Δ :=
  ⟨fun i => .var (r i),fun i => .svar (r i)⟩

def pushN (t : LFPNumTerm Δ) (σ : Sub Γ Δ) : Sub (.num :: Γ) Δ where
  num
    | .here => t
    | .there i => σ.num i
  str
    | .there i => σ.str i

def pushS (t : LFPStrTerm Δ) (σ : Sub Γ Δ) : Sub (.str :: Γ) Δ where
  num
    | .there i => σ.num i
  str
    | .here => t
    | .there i => σ.str i

def tuple {Δ} : {Γ : List Sort2} → Sub Γ Δ → TermEnv Δ Γ
  | [], _ => .nil
  | .num :: _, σ => .consNum (σ.num .here)
      (tuple ⟨fun i => σ.num (.there i),fun i => σ.str (.there i)⟩)
  | .str :: _, σ => .consStr (σ.str .here)
      (tuple ⟨fun i => σ.num (.there i),fun i => σ.str (.there i)⟩)

variable (σ : Sub Γ Δ)

mutual
def natT : LFPNumTerm Γ → LFPNumTerm Δ
  | .var i => σ.num i
  | .zero => .zero
  | .one => .one
  | .add a b => .add (natT a) (natT b)
  | .mul a b => .mul (natT a) (natT b)
  | .pd a => .pd (natT a)
  | .len a => .len (strT a)
  | .fSE a b => .fSE (strT a) (strT b)
  | .minNum t φ args => .minNum t φ (envT args)
def strT : LFPStrTerm Γ → LFPStrTerm Δ
  | .svar i => σ.str i
  | .compStr t φ args => .compStr t φ (envT args)
  | .limRec G H t n args => .limRec G H t (natT n) (envT args)
def envT : {Θ : List Sort2} → TermEnv Γ Θ → TermEnv Δ Θ
  | _, .nil => .nil
  | _, .consNum t rest => .consNum (natT t) (envT rest)
  | _, .consStr t rest => .consStr (strT t) (envT rest)
end

def propT : OpenFormula Γ → OpenFormula Δ
  | .eqNum a b => .eqNum (σ.natT a) (σ.natT b)
  | .eqStr a b => .eqStr (σ.strT a) (σ.strT b)
  | .leNum a b => .leNum (σ.natT a) (σ.natT b)
  | .bit a b => .bit (σ.strT a) (σ.natT b)
  | .not a => .not (propT a)
  | .and a b => .and (propT a) (propT b)
  | .or a b => .or (propT a) (propT b)
  | .imp a b => .imp (propT a) (propT b)


variable {I : LFPInterp.{u}} {ρ : Env I.Num I.Str Δ} {η : Env I.Num I.Str Γ}

structure Matches (σ : Sub Γ Δ) (I : LFPInterp.{u}) (ρ : Env I.Num I.Str Δ)
    (η : Env I.Num I.Str Γ) : Prop where
  n : ∀ i, (σ.num i).eval I ρ = η i
  s : ∀ i, (σ.str i).eval I ρ = η i

variable {σ}

theorem Matches.tuple (h : σ.Matches I ρ η) :
    σ.tuple.eval I ρ = η := by
  induction Γ with
  | nil =>
    ext i v
    cases v
  | cons s Γ ih =>
    let τ : Sub Γ Δ := ⟨fun i => σ.num (.there i),fun i => σ.str (.there i)⟩
    let ξ : Env I.Num I.Str Γ := ⟨fun i => η (.there i)⟩
    have ht : τ.Matches I ρ ξ := ⟨fun i => h.n (.there i),fun i => h.s (.there i)⟩
    specialize ih ht
    cases s <;> ext i v <;> cases v
    · exact h.n .here
    · exact congrArg (fun ψ : Env I.Num I.Str Γ => ψ _) ih
    · exact h.s .here
    · exact congrArg (fun ψ : Env I.Num I.Str Γ => ψ _) ih

theorem Matches.pushN (h : σ.Matches I ρ η) (a : LFPNumTerm Δ) :
    (Sub.pushN a σ).Matches I ρ (ScopedEnv.cons (a.eval I ρ) η) := by
  constructor
  · intro i
    cases i with
    | here => rfl
    | there j => exact h.n j
  · intro i
    cases i with
    | there j => exact h.s j

theorem Matches.pushS (h : σ.Matches I ρ η) (a : LFPStrTerm Δ) :
    (Sub.pushS a σ).Matches I ρ (ScopedEnv.cons (a.eval I ρ) η) := by
  constructor
  · intro i
    cases i with
    | there j => exact h.n j
  · intro i
    cases i with
    | here => rfl
    | there j => exact h.s j


mutual
theorem Matches.evalN (h : σ.Matches I ρ η) (a : LFPNumTerm Γ) :
    (σ.natT a).eval I ρ = a.eval I η := by
  match a with
  | .var i => exact h.n i
  | .zero | .one => rfl
  | .add b c | .mul b c => simp only [natT,LFPNumTerm.eval,Matches.evalN h b,Matches.evalN h c]
  | .pd b => simp only [natT,LFPNumTerm.eval,Matches.evalN h b]
  | .len b => simp only [natT,LFPNumTerm.eval,Matches.evalS h b]
  | .fSE b c => simp only [natT,LFPNumTerm.eval,Matches.evalS h b,Matches.evalS h c]
  | .minNum _ _ x => simp only [natT,LFPNumTerm.eval,Matches.evalE h x]

theorem Matches.evalS (h : σ.Matches I ρ η) (a : LFPStrTerm Γ) :
    (σ.strT a).eval I ρ = a.eval I η := by
  match a with
  | .svar i => exact h.s i
  | .compStr _ _ x => simp only [strT,LFPStrTerm.eval,Matches.evalE h x]
  | .limRec _ _ _ b x => simp only [strT,LFPStrTerm.eval,Matches.evalN h b,Matches.evalE h x]

theorem Matches.evalE {Θ : List Sort2} (h : σ.Matches I ρ η) (a : TermEnv Γ Θ) :
    (σ.envT a).eval I ρ = a.eval I η := by
  match a with
  | .nil => rfl
  | .consNum b x => simp only [envT,TermEnv.eval,Matches.evalN h b,Matches.evalE h x]
  | .consStr b x => simp only [envT,TermEnv.eval,Matches.evalS h b,Matches.evalE h x]
end

theorem Matches.realize (h : σ.Matches I ρ η) (φ : OpenFormula Γ) :
    (σ.propT φ).Realize I ρ ↔ φ.Realize I η := by
  match φ with
  | .eqNum a b | .leNum a b => simp only [propT,OpenFormula.Realize,h.evalN]
  | .eqStr a b => simp only [propT,OpenFormula.Realize,h.evalS]
  | .bit a b => simp only [propT,OpenFormula.Realize,h.evalN,h.evalS]
  | .not a => exact not_congr (Matches.realize h a)
  | .and a b => exact and_congr (Matches.realize h a) (Matches.realize h b)
  | .or a b => exact or_congr (Matches.realize h a) (Matches.realize h b)
  | .imp a b => exact imp_congr (Matches.realize h a) (Matches.realize h b)

end Sub

end Internal
end FeasibleLowerBounds
