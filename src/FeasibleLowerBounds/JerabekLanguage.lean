module
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Satisfiability

/-!
First-order signature following E. Jeřábek, Definitions 2.1 and 2.2 of The strength of sharply
bounded induction. Variable order is parameters, index and then recursive result. Function
names are intensional.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

abbrev Args (α : Type) (n : ℕ) := Fin n → α

abbrev prepend {α : Type} (a : α) (v : Args α n) : Args α (n+1) := Fin.cons a v

inductive Basic : ℕ → Type where
  | zero : Basic 0
  | succ : Basic 1
  | plus : Basic 2
  | times : Basic 2
  | shift : Basic 2
  | length : Basic 1
  | smash : Basic 2

mutual
inductive Symbol : ℕ → Type where
  | base {n : ℕ} : Basic n → Symbol n
  | name {n : ℕ} : Body n → Symbol n
  | recursion {n : ℕ} : Symbol n → Symbol (n+2) → Symbol (n+2) →
      Symbol (n+1) → Symbol (n+1)

inductive Body : ℕ → Type where
  | var {n : ℕ} : Fin n → Body n
  | app {n m : ℕ} : Symbol m → (Fin m → Body n) → Body n
end

inductive Relation : ℕ → Type where
  | le : Relation 2

abbrev L : Language.{0,0} where
  Functions := Symbol
  Relations := Relation

abbrev X (n : ℕ) := L.Term (Empty ⊕ Fin n)
abbrev Y (n : ℕ) := L.BoundedFormula Empty n

def vars : Args (Body n) n := Body.var
def free : Args (X n) n := fun i => .var (.inr i)

def last (v : Args α n) (x : α) : Args α (n+1) := Fin.snoc v x

theorem map_last {α β : Type} (f : α → β) (v : Args α n) (x : α) :
    (fun i => f (last v x i)) = last (fun i => f (v i)) (f x) := by
  funext i
  cases i using Fin.lastCases <;> simp [last]

theorem map_push {α β : Type} (f : α → β) (v : Args α n) (x : α) :
    (fun i => f (prepend x v i)) = prepend (f x) (fun i => f (v i)) := by
  funext i
  cases i using Fin.cases <;> simp [prepend]

namespace Body
def sub (v : Args (Body m) n) : Body n → Body m
  | .var i => v i
  | .app f t => .app f (fun i => sub v (t i))

def render (v : Args (X m) n) : Body n → X m
  | .var i => v i
  | .app f t => .func f (fun i => render v (t i))

def zero : Body n := .app (.base .zero) Fin.elim0
def succ (x : Body n) : Body n := .app (.base .succ) ![x]
def one : Body n := succ zero
def two : Body n := succ one
def plus (x y : Body n) : Body n := .app (.base .plus) ![x,y]
def times (x y : Body n) : Body n := .app (.base .times) ![x,y]
def shift (x i : Body n) : Body n := .app (.base .shift) ![x,i]
def half (x : Body n) := shift x one
def length (x : Body n) : Body n := .app (.base .length) ![x]
def smash (x y : Body n) : Body n := .app (.base .smash) ![x,y]

inductive Arithmetic : Body n → Prop where
  | var (i) : Arithmetic (.var i)
  | base {r : ℕ} {b : Basic r} {v : Fin r → Body n} :
      (∀ i, Arithmetic (v i)) → Arithmetic (.app (.base b) v)

variable {M : Type} [L.Structure M]

def eval (ρ : Args M n) : Body n → M
  | .var i => ρ i
  | .app f v => funMap (L := L) f (fun i => eval ρ (v i))

theorem sub_eval (v : Args (Body m) n) (ρ : Args M m) (t : Body n) :
    (t.sub v).eval ρ = t.eval (fun i => (v i).eval ρ) := by
  match t with
  | .var i => rfl
  | .app f a => exact congrArg (funMap (L := L) f) (funext fun i => sub_eval v ρ (a i))

theorem render_eval (v : Args (X m) n) (ρ : Args M m) (t : Body n) :
    (t.render v).realize (Sum.elim Empty.elim ρ) =
      t.eval (fun i => (v i).realize (Sum.elim Empty.elim ρ)) := by
  match t with
  | .var i => rfl
  | .app f a => exact congrArg (funMap (L := L) f) (funext fun i => render_eval v ρ (a i))

theorem sub_arith {v : Args (Body m) n} (h : ∀ i, (v i).Arithmetic) {t : Body n}
    (ht : t.Arithmetic) : (t.sub v).Arithmetic := by
  induction ht with
  | var i => exact h i
  | base _ ih => exact .base ih
end Body

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
