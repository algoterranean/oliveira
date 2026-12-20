module
public import FeasibleLowerBounds.JerabekInduction

/-!
The first-order theory of Jeřábek, Definitions 2.1 and 2.2. All members are sentences over the
signature L. Each predicate is universally closed over its displayed variables.

Emil Jeřábek, The strength of sharply bounded induction (2006), pp. 2–3 of the preprint.
https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=2
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

namespace Scheme
open Body

def x : Body 1 := .var 0
def u : Body 2 := .var 0
def v : Body 2 := .var 1
def arg : Body (n+1) := .var 0

def params : Args (Body (n+1)) n := fun i => .var i.castSucc
def y : Body (n+1) := .var (Fin.last n)

def named (t : Body n) : Pred n := .eq (.app (.name t) vars) t

variable (g : Symbol n) (h₀ h₁ : Symbol (n+2)) (b : Symbol (n+1))

def bound : Pred (n+1) := .le (.app (.recursion g h₀ h₁ b) vars) (.app b vars)

def start : Pred n :=
  let w := last vars Body.zero
  .imp (.le (.app g vars) (.app b w)) (.eq (.app (.recursion g h₀ h₁ b) w) (.app g vars))

def even : Pred (n+1) :=
  let f := Symbol.recursion g h₀ h₁ b
  let r := Body.app h₀ (last vars (.app f vars))
  let w := last params (Body.times Body.two y)
  .imp ((Pred.eq y Body.zero).neg.conj (.le r (.app b w))) (.eq (.app f w) r)

def odd : Pred (n+1) :=
  let f := Symbol.recursion g h₀ h₁ b
  let r := Body.app h₁ (last vars (.app f vars))
  let w := last params (Body.succ (Body.times Body.two y))
  .imp (.le r (.app b w)) (.eq (.app f w) r)

end Scheme

open Scheme

/-- Keep the two induction classes separate from the common arithmetic
and defining axioms. This also permits an audit with narrower schemes. -/
inductive Axiom (I J : ∀ {r : ℕ}, Pred r → Prop) : L.Sentence → Prop where
  | az : Axiom I J (close (.eq (x.plus .zero) x))
  | add : Axiom I J (close (.eq (u.plus v.succ) (u.plus v).succ))
  | mz : Axiom I J (close (.eq (x.times .zero) .zero))
  | mul : Axiom I J (close (.eq (u.times v.succ) ((u.times v).plus u)))
  | oz : Axiom I J (close (.le .zero x))
  | order : Axiom I J (close ((Pred.le v.succ u).equiv (.lt v u)))
  | first : Axiom I J (close (.eq (x.shift .zero) x))
  | bit : Axiom I J (close ((Pred.eq (u.shift v) (.times .two (u.shift v.succ))).disj
      (.eq (u.shift v) (.succ (.times .two (u.shift v.succ))))))
  | empty : Axiom I J (close (n := 0) (.eq (.length .zero) .zero))
  | more : Axiom I J (close (.imp (Pred.eq x .zero).neg (.eq x.length x.half.length.succ)))
  | unit : Axiom I J (close (n := 0) (.eq (.smash .zero .one) .one))
  | smash : Axiom I J (close (.imp (Pred.eq u .zero).neg
      ((Pred.eq (u.smash .one) (.times .two (u.half.smash .one))).conj
        (.eq (v.smash u) (.times (v.smash .one) (v.smash u.half))))))
  | ind {n : ℕ} {p : Pred (n+1)} : I p → Axiom I J (induction p arg arg.succ)
  | name {n : ℕ} (t : Body n) : Axiom I J (close (named t))
  | bound {n : ℕ} (g : Symbol n) (h₀ h₁ : Symbol (n+2)) (b : Symbol (n+1)) :
      Axiom I J (close (Scheme.bound g h₀ h₁ b))
  | start {n : ℕ} (g : Symbol n) (h₀ h₁ : Symbol (n+2)) (b : Symbol (n+1)) :
      Axiom I J (close (Scheme.start g h₀ h₁ b))
  | even {n : ℕ} (g : Symbol n) (h₀ h₁ : Symbol (n+2)) (b : Symbol (n+1)) :
      Axiom I J (close (Scheme.even g h₀ h₁ b))
  | odd {n : ℕ} (g : Symbol n) (h₀ h₁ : Symbol (n+2)) (b : Symbol (n+1)) :
      Axiom I J (close (Scheme.odd g h₀ h₁ b))
  | pind {n : ℕ} {p : Pred (n+1)} : J p → Axiom I J (induction p arg.half arg)

def PV₁ : L.Theory := {φ | Axiom Pred.Sharp Pred.QF φ}

inductive Pred.Atomic : {r : ℕ} → Pred r → Prop
  | eq {r : ℕ} (a b : Body r) : Atomic (.eq a b)
  | le {r : ℕ} (a b : Body r) : Atomic (.le a b)

theorem Pred.Atomic.qf {p : Pred n} (h : p.Atomic) : p.QF := by
  cases h with
  | eq a b => exact .eq a b
  | le a b => exact .le a b

def Pred.OpenBasic (p : Pred n) : Prop := p.Sharp ∧ p.QF

/-- Same signature and defining equations, with open basic IND and
only equality or order PIND. -/
def Fragment : L.Theory := {φ | Axiom Pred.OpenBasic Pred.Atomic φ}

theorem fragment_subset : Fragment ⊆ PV₁ := by
  intro p hp
  change Axiom Pred.Sharp Pred.QF p
  change Axiom Pred.OpenBasic Pred.Atomic p at hp
  cases hp with
  | ind h => exact .ind h.1
  | pind h => exact .pind h.qf
  | _ => constructor

scoped instance fragment_model (M : Type) [L.Structure M] [h : M ⊨ PV₁] :
    M ⊨ Fragment := h.mono fragment_subset

variable {M : Type} [L.Structure M] [M ⊨ Fragment]

theorem instance_of {p : Pred n} (h : Axiom Pred.OpenBasic Pred.Atomic (close p))
    (ρ : Args M n) : p.holds ρ :=
  (close_iff M p).mp (Fragment.realize_sentence_of_mem (show close p ∈ Fragment from h)) ρ

theorem ind {p : Pred (n+1)} (hp : p.OpenBasic) (ρ : Args M n)
    (hb : p.holds (prepend (zero M) ρ))
    (hs : ∀ a, p.holds (prepend a ρ) → p.holds (prepend (succ a) ρ)) :
    ∀ a, p.holds (prepend a ρ) := by
  have h := (induction_iff M p arg arg.succ).mp
    (Fragment.realize_sentence_of_mem (show Axiom Pred.OpenBasic Pred.Atomic _ from .ind hp)) ρ hb
  apply h
  intro a
  rw [Body.at_succ]
  exact hs a

theorem pind {p : Pred (n+1)} (hp : p.Atomic) (ρ : Args M n)
    (hb : p.holds (prepend (zero M) ρ))
    (hs : ∀ a, p.holds (prepend (shift a (succ (zero M))) ρ) → p.holds (prepend a ρ)) :
    ∀ a, p.holds (prepend a ρ) := by
  have h := (induction_iff M p arg.half arg).mp
    (Fragment.realize_sentence_of_mem (show Axiom Pred.OpenBasic Pred.Atomic _ from .pind hp)) ρ hb
  apply h
  intro a
  rw [Body.half,Body.at_shift,Body.one,Body.at_succ,Body.at_zero]
  exact hs a

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
