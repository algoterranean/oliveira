module
public import FeasibleLowerBounds.GroundSound

/-! Construct a two-sorted structure from any truth assignment satisfying the ground laws. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Ground

structure Table (Γ : List Sort2) where
  v : F Γ → Prop
  law : ∀ {p}, Law p → holds v p

namespace Table
noncomputable section
variable (D : Table Γ)

def ns : Setoid (N Γ) where
  r a b := D.v (.eqNum a b)
  iseqv := ⟨fun a => D.law (.logic (.nrefl a)),
    fun {a b} => D.law (.logic (.nsym a b)),fun {a b c} => D.law (.logic (.ntrans a b c))⟩

def ss : Setoid (S Γ) where
  r a b := D.v (.eqStr a b)
  iseqv := ⟨fun a => D.law (.logic (.srefl a)),
    fun {a b} => D.law (.logic (.ssym a b)),fun {a b c} => D.law (.logic (.strans a b c))⟩

abbrev Num := Quotient D.ns
abbrev Str := Quotient D.ss
def n (a : N Γ) : D.Num := Quotient.mk D.ns a
def s (a : S Γ) : D.Str := Quotient.mk D.ss a

theorem n_eq (a b : N Γ) : D.n a = D.n b ↔ D.v (.eqNum a b) :=
  ⟨Quotient.exact,@Quotient.sound _ D.ns a b⟩
theorem s_eq (a b : S Γ) : D.s a = D.s b ↔ D.v (.eqStr a b) :=
  ⟨Quotient.exact,@Quotient.sound _ D.ss a b⟩
theorem n_out (x : D.Num) : D.n x.out = x := Quotient.out_eq x
theorem s_out (x : D.Str) : D.s x.out = x := Quotient.out_eq x
theorem same_n (a : N Γ) : D.v (.eqNum (D.n a).out a) := (D.n_eq _ _).mp (D.n_out _)
theorem same_s (x : S Γ) : D.v (.eqStr (D.s x).out x) := (D.s_eq _ _).mp (D.s_out _)

def reps (ρ : Env D.Num D.Str Δ) : Sub Δ Γ :=
  ⟨fun i => (show D.Num from ρ i).out,fun i => (show D.Str from ρ i).out⟩

def interp : LFPInterp where
  Num := D.Num
  Str := D.Str
  zero := D.n .zero
  one := D.n .one
  add x y := D.n (.add x.out y.out)
  mul x y := D.n (.mul x.out y.out)
  pd x := D.n (.pd x.out)
  le x y := D.v (.leNum x.out y.out)
  len X := D.n (.len X.out)
  fSE X Y := D.n (.fSE X.out Y.out)
  bit X y := D.v (.bit X.out y.out)
  compStrVal t φ ρ := D.s (.compStr t φ (D.reps ρ).tuple)
  minNumVal t φ ρ := D.n (.minNum t φ (D.reps ρ).tuple)
  limRecVal G H t k ρ := D.s (.limRec G H t k.out (D.reps ρ).tuple)

local notation "I" => D.interp

def vars : Env D.interp.Num D.interp.Str Γ :=
  ⟨fun {i} => match i with
    | .num => fun a => D.n (.var a)
    | .str => fun X => D.s (.svar X)⟩

theorem add (x y : N Γ) : (I).add (D.n x) (D.n y) = D.n (.add x y) := by
  have h := D.law (.logic (.add (D.n x).out x (D.n y).out y))
  simp only [holds] at h
  exact (D.n_eq _ _).mpr (h (D.same_n x) (D.same_n y))

theorem mul (x y : N Γ) : (I).mul (D.n x) (D.n y) = D.n (.mul x y) := by
  have h := D.law (.logic (.mul (D.n x).out x (D.n y).out y))
  simp only [holds] at h
  exact (D.n_eq _ _).mpr (h (D.same_n x) (D.same_n y))

theorem pd (x : N Γ) : (I).pd (D.n x) = D.n (.pd x) := by
  have h := D.law (.logic (.pd (D.n x).out x))
  simp only [holds] at h
  exact (D.n_eq _ _).mpr (h (D.same_n x))

theorem len (X : S Γ) : (I).len (D.s X) = D.n (.len X) := by
  have h := D.law (.logic (.len (D.s X).out X))
  simp only [holds] at h
  exact (D.n_eq _ _).mpr (h (D.same_s X))

theorem fSE (X Y : S Γ) : (I).fSE (D.s X) (D.s Y) = D.n (.fSE X Y) := by
  have h := D.law (.logic (.fSE (D.s X).out X (D.s Y).out Y))
  simp only [holds] at h
  exact (D.n_eq _ _).mpr (h (D.same_s X) (D.same_s Y))

theorem le (x y : N Γ) : (I).le (D.n x) (D.n y) ↔ D.v (.leNum x y) := by
  have h := D.law (.logic (.le (D.n x).out x (D.n y).out y))
  simp only [bi,holds] at h
  have g := h (D.same_n x) (D.same_n y)
  exact ⟨g.1,g.2⟩

theorem bit (X : S Γ) (y : N Γ) : (I).bit (D.s X) (D.n y) ↔ D.v (.bit X y) := by
  have h := D.law (.logic (.bit (D.s X).out X (D.n y).out y))
  simp only [bi,holds] at h
  have g := h (D.same_s X) (D.same_n y)
  exact ⟨g.1,g.2⟩

mutual

theorem evalN (x : N Γ) : x.eval I D.vars = D.n x := by
  match x with
  | .var _ | .zero | .one => rfl
  | .add a b => rw [LFPNumTerm.eval,evalN a,evalN b,D.add]
  | .mul a b => rw [LFPNumTerm.eval,evalN a,evalN b,D.mul]
  | .pd a => rw [LFPNumTerm.eval,evalN a,D.pd]
  | .len X => rw [LFPNumTerm.eval,evalS X,D.len]
  | .fSE X Y => rw [LFPNumTerm.eval,evalS X,evalS Y,D.fSE]
  | .minNum t φ a =>
    have h := D.law (.logic (.min t φ (D.reps (a.eval I D.vars)).tuple a))
    rw [holds] at h
    exact (D.n_eq _ _).mpr (h (evalE a))

theorem evalS (x : S Γ) : x.eval I D.vars = D.s x := by
  match x with
  | .svar _ => rfl
  | .compStr t φ a =>
    have h := D.law (.logic (.comp t φ (D.reps (a.eval I D.vars)).tuple a))
    rw [holds] at h
    exact (D.s_eq _ _).mpr (h (evalE a))
  | .limRec G H t y a =>
    have h := D.law (.logic (.recEq G H t (D.n y).out y (D.reps (a.eval I D.vars)).tuple a))
    simp only [holds] at h
    rw [LFPStrTerm.eval,evalN y]
    exact (D.s_eq _ _).mpr (h (D.same_n y) (evalE a))

theorem evalE {Δ} (a : TermEnv Γ Δ) : holds D.v (same (D.reps (a.eval I D.vars)).tuple a) := by
  match a with
  | .nil => exact D.law (.logic (.nrefl .zero))
  | .consNum x t =>
    rw [TermEnv.eval,evalN x]
    exact ⟨D.same_n x,evalE t⟩
  | .consStr X t =>
    rw [TermEnv.eval,evalS X]
    exact ⟨D.same_s X,evalE t⟩
end

theorem truth (p : F Γ) : p.Realize I D.vars ↔ holds D.v p := by
  match p with
  | .eqNum a b => rw [OpenFormula.Realize,D.evalN,D.evalN]; exact D.n_eq _ _
  | .eqStr a b => rw [OpenFormula.Realize,D.evalS,D.evalS]; exact D.s_eq _ _
  | .leNum a b => rw [OpenFormula.Realize,D.evalN,D.evalN,D.le]; rfl
  | .bit a b => rw [OpenFormula.Realize,D.evalS,D.evalN,D.bit]; rfl
  | .not a => exact not_congr (truth a)
  | .and a b => exact and_congr (truth a) (truth b)
  | .or a b => exact or_congr (truth a) (truth b)
  | .imp a b => exact imp_congr (truth a) (truth b)

theorem realized {p : F Γ} (h : Law p) : p.Realize I D.vars := (D.truth p).mpr (D.law h)
theorem reps_match (ρ : Env D.Num D.Str Δ) :
    (D.reps ρ).Matches I D.vars ρ :=
  ⟨fun _ => (D.evalN _).trans (D.n_out _),fun _ => (D.evalS _).trans (D.s_out _)⟩

end
end Table
end Ground

end Internal
end FeasibleLowerBounds
