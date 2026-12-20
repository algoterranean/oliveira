module
public import FeasibleLowerBounds.WordScan

/-! Erase both VPV sorts to word programs indexed only by arity. Number variables receive canonical unary markers. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Erase

def slot {s : Sort2} : {Γ : List Sort2} → ScopedVar Γ s → Fin Γ.length
  | _ :: _, .here => 0
  | _ :: _, .there i => (slot i).succ

def bound : L2NumTerm Γ → Expr Γ.length
  | .zero => .zero
  | .one => .one
  | .var i => .var (slot i)
  | .len i => .mark (.var (slot i))
  | .add a b => .add (bound a) (bound b)
  | .mul a b => .mul (bound a) (bound b)

def different : Test 3 :=
  .not (.iff (.bit (.var 1) (.var 0)) (.bit (.var 2) (.var 0)))

def pair {W : Type u} (X Y : W) : Vec W 2 := push X (push Y Fin.elim0)

def firstDiff (X Y : Expr n) :=
  Expr.loop .zero (Probe.advance different) Probe.next (.mark X) (pair X Y)

mutual
def num : {Γ : List Sort2} → LFPNumTerm Γ → Expr Γ.length
  | _, .zero => .zero
  | _, .one => .one
  | _, .var i => .var (slot i)
  | _, .add a b => .add (num a) (num b)
  | _, .mul a b => .mul (num a) (num b)
  | _, .pd a => .drop (num a)
  | _, .len X => .mark (str X)
  | _, .fSE X Y => firstDiff (str X) (str Y)
  | _, .minNum t p σ => .subst (Probe.first (prop p) (bound t)) (tuple σ)
def str : {Γ : List Sort2} → LFPStrTerm Γ → Expr Γ.length
  | _, .svar i => .var (slot i)
  | _, .compStr t p σ => .subst (Probe.table (prop p) (bound t)) (tuple σ)
  | _, .limRec G H t a σ => .loop (str G) (str H) (bound t) (num a) (tuple σ)
def prop : {Γ : List Sort2} → OpenFormula Γ → Test Γ.length
  | _, .eqNum a b => .eq (num a) (num b)
  | _, .eqStr X Y => .eq (str X) (str Y)
  | _, .leNum a b => .le (num a) (num b)
  | _, .bit X a => .bit (str X) (num a)
  | _, .not p => .not (prop p)
  | _, .and p q => .and (prop p) (prop q)
  | _, .or p q => .or (prop p) (prop q)
  | _, .imp p q => .imp (prop p) (prop q)
def tuple : {Γ Δ : List Sort2} → TermEnv Γ Δ → Vec (Expr Γ.length) Δ.length
  | _, [], .nil => Fin.elim0
  | _, _ :: _, .consNum x xs => push (num x) (tuple xs)
  | _, _ :: _, .consStr x xs => push (str x) (tuple xs)
end

variable (A : Ops.{0})
abbrev Context (Γ : List Sort2) := Env A.Index A.W Γ

def raw : {s : Sort2} → SortCarrier A.Index A.W s → A.W
  | .num, x => (show A.Index from x).val
  | .str, x => x

def pack : {Γ : List Sort2} → Context A Γ → Vec A.W Γ.length
  | [], _ => Fin.elim0
  | s :: Γ, ρ => push (raw A (s := s) (ρ .here))
      (pack (Γ := Γ) ⟨fun v => ρ (.there v)⟩)

theorem entry (ρ : Context A Γ) {s} (i : ScopedVar Γ s) :
    pack A ρ (slot i) = raw A (s := s) (ρ i) := by
  induction Γ with
  | nil => cases i
  | cons t Γ ih =>
    cases i with
    | here => rfl
    | there v =>
      rw [slot,pack,push,Fin.cons_succ]
      exact ih _ v

theorem pack_num (ρ : Context A Γ) (x : A.Index) :
    pack A (Γ := .num :: Γ) (ScopedEnv.cons x ρ) = push x.val (pack A ρ) := rfl
theorem pack_str (ρ : Context A Γ) (x : A.W) :
    pack A (Γ := .str :: Γ) (ScopedEnv.cons x ρ) = push x (pack A ρ) := rfl

theorem different_spec (X Y i : A.W) :
    different.holds A (push i (pair X Y)) ↔ ¬ (A.bit X i ↔ A.bit Y i) :=
  not_congr (Test.iff_spec _ _ _ _)

theorem pair_eval (X Y : Expr n) (ρ : Vec A.W n) :
    (fun i => ((pair X Y) i).eval A ρ) = pair (X.eval A ρ) (Y.eval A ρ) := by
  rw [pair,Probe.eval_push,Probe.eval_push]
  have h : (fun i : Fin 0 => (Fin.elim0 i : Expr n).eval A ρ) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [h]; rfl

end Erase

end Word

end Internal
end FeasibleLowerBounds
