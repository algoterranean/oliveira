module
public import FeasibleLowerBounds.FiniteProof

/-! Interpret the auxiliary constants by arbitrary failed steps, when they exist. The choice is external to the numeric language. No bound or algorithm is required of it. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Bootstrap
set_option linter.unusedSectionVars false
variable {R : Type} [Zero R] [Add R] [Mul R] [LE R]
open Digits
open Digits.Recursion (statement polynomial circuit)

namespace Calculus

namespace Witness
noncomputable section
open Classical
variable (P : Presentation R) (ρ : Vec R 9)

def counter (p : R → Prop) : R :=
  if h : ∃ x, ¬ p x then Classical.choose h else 0

theorem all_of_counter {p : R → Prop} (h : p (counter p)) : ∀ x, p x := by
  intro x
  by_contra hn
  have he : ∃ x, ¬p x := ⟨x,hn⟩
  rw [counter,dite_eq_left he] at h
  exact (Classical.choose_spec he) h

def rel (e : Bool) : R → R → Prop := if e then Eq else (· ≤ ·)
theorem rel_ok (e : Bool) : (rel e : R → R → Prop) = Eq ∨
    (rel e : R → R → Prop) = (· ≤ ·) := by
  cases e <;> simp [rel]

def check (e : Bool) (a b : T (n+1)) (v : Vec R n) (x : R) :=
  rel e (P.run a (push x v)) (P.run b (push x v))

mutual
def eval : Tree → R
  | .input i => ρ i
  | .zero => 0
  | .succ x => P.s (eval x)
  | .add x y => eval x + eval y
  | .mul x y => eval x * eval y
  | .len x => P.len (eval x)
  | .shr x y => P.shr (eval x) (eval y)
  | .smash x y => P.smash (eval x) (eval y)
  | .app a v => P.run a (fun i => eval (v i))
  | .fail p => counter (fun x => condition p x → condition p (P.s x))
  | .gap e a b v =>
    let t := check P e a b (fun i => eval (v i))
    counter (fun x => t (P.shr x (P.s 0)) → t x)

def poly : Poly → R → R
  | .var => id
  | .const a => fun _ => eval a
  | .succ a => fun x => P.s (poly a x)
  | .add a b => fun x => poly a x + poly b x
  | .mul a b => fun x => poly a x * poly b x

def condition : Condition → R → Prop
  | .eq a b => fun x => poly a x = poly b x
  | .le a b => fun x => poly a x ≤ poly b x
  | .disj p q => fun x => condition p x ∨ condition q x
  | .imp p q => fun x => condition p x → condition q x
end

def v : F → Prop
  | .eq x y => eval P ρ x = eval P ρ y
  | .le x y => eval P ρ x ≤ eval P ρ y
  | _ => False

theorem polynomial (a : Poly) : Polynomial P.s (poly P ρ a) := by
  match a with
  | .var => exact .arg
  | .const _ => exact .param _
  | .succ a => exact .succ (polynomial a)
  | .add a b => exact .add (polynomial a) (polynomial b)
  | .mul a b => exact .mul (polynomial a) (polynomial b)

theorem formula (p : Condition) : Open P.s (condition P ρ p) := by
  match p with
  | .eq a b => exact .eq (polynomial P ρ a) (polynomial P ρ b)
  | .le a b => exact .le (polynomial P ρ a) (polynomial P ρ b)
  | .disj p q => exact .disj (formula p) (formula q)
  | .imp p q => exact .imp (formula p) (formula q)

theorem subst_poly (x : Tree) (a : Poly) :
    eval P ρ (a.atWord x) = poly P ρ a (eval P ρ x) := by
  match a with
  | .var | .const _ => rfl
  | .succ a => exact congrArg P.s (subst_poly x a)
  | .add a b => exact congrArg₂ (· + ·) (subst_poly x a) (subst_poly x b)
  | .mul a b => exact congrArg₂ (· * ·) (subst_poly x a) (subst_poly x b)

theorem subst_condition (x : Tree) (p : Condition) :
    holds (v P ρ) (p.atWord x) ↔ condition P ρ p (eval P ρ x) := by
  match p with
  | .eq a b | .le a b => simp only [Condition.atWord,holds,v,subst_poly,condition]
  | .disj p q => exact or_congr (subst_condition x p) (subst_condition x q)
  | .imp p q => exact imp_congr (subst_condition x p) (subst_condition x q)


theorem push_eval (x : Tree) (w : Vec Tree n) :
    (fun i => eval P ρ (push x w i)) = push (eval P ρ x) (fun i => eval P ρ (w i)) := by
  funext i
  cases i using Fin.cases <;> simp [push]

theorem atom_eval (e : Bool) (a b : T (n+1)) (w : Vec Tree n) (x : Tree) :
    holds (v P ρ) (atom e a b w x) ↔ check P e a b (fun i => eval P ρ (w i)) (eval P ρ x) := by
  cases e <;> simp [atom,holds,v,eval,push_eval,check,rel]

theorem same_eval (w z : Vec Tree n) (h : holds (v P ρ) (same w z)) :
    (fun i => eval P ρ (w i)) = fun i => eval P ρ (z i) := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [same,holds] at h
    funext i
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => exact congrFun (ih (fun j => w j.succ) (fun j => z j.succ) h.2) i

end
end Witness

end Calculus

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
