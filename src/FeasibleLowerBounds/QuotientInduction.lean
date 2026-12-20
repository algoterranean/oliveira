module
public import FeasibleLowerBounds.Diagram

/-! Represent every permitted induction predicate in the quotient using a ground template with named parameters. Witness instances then imply both induction schemes. -/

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

namespace Diagram
noncomputable section
open Tree

variable (A : Diagram)

theorem quote_poly {f : A.Carrier → A.Carrier} (h : Polynomial A.s f) :
    ∃ p : Poly, ∀ x, A.q (p.atWord x) = f (A.q x) := by
  induction h with
  | arg => exact ⟨.var,fun _ => rfl⟩
  | param c => exact ⟨.const c.out,fun _ => A.out _⟩
  | succ _ i =>
    obtain ⟨p,hp⟩ := i
    exact ⟨.succ p,fun x => by rw [Poly.atWord,A.succ,hp]⟩
  | add _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨.add p q,fun x => by rw [Poly.atWord,A.add,hp,hq]⟩
  | mul _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨.mul p q,fun x => by rw [Poly.atWord,A.mul,hp,hq]⟩

theorem quote_open {p : A.Carrier → Prop} (h : Open A.s p) :
    ∃ c : Condition, ∀ x, holds A.v (c.atWord x) ↔ p (A.q x) := by
  induction h with
  | eq f g =>
    obtain ⟨a,ha⟩ := A.quote_poly f
    obtain ⟨b,hb⟩ := A.quote_poly g
    exact ⟨.eq a b,fun x => by simp only [Condition.atWord,holds,A.eq,ha,hb]⟩
  | le f g =>
    obtain ⟨a,ha⟩ := A.quote_poly f
    obtain ⟨b,hb⟩ := A.quote_poly g
    exact ⟨.le a b,fun x => by simp only [Condition.atWord,holds,A.le,ha,hb]⟩
  | disj _ _ i j =>
    obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    exact ⟨.disj a b,fun x => or_congr (ha x) (hb x)⟩
  | imp _ _ i j =>
    obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    exact ⟨.imp a b,fun x => imp_congr (ha x) (hb x)⟩

theorem induction {p : A.Carrier → Prop} (h : Open A.s p) (h0 : p 0)
    (hs : ∀ x, p x → p (A.s x)) (x : A.Carrier) : p x := by
  obtain ⟨c,hc⟩ := A.quote_open h
  have H := A.law (.ind c x.out)
  simp only [holds,hc,A.zero,A.succ,A.out] at H
  exact H h0 (hs _)

theorem pind (a b : T (n+1)) (v : Vec A.Carrier n) (E : A.Carrier → A.Carrier → Prop)
    (he : E = Eq ∨ E = (· ≤ ·))
    (h0 : E (A.run a (push 0 v)) (A.run b (push 0 v)))
    (hs : ∀ x, E (A.run a (push (A.shift x (A.s 0)) v)) (A.run b (push (A.shift x (A.s 0)) v)) →
      E (A.run a (push x v)) (A.run b (push x v))) (x : A.Carrier) :
    E (A.run a (push x v)) (A.run b (push x v)) := by
  rcases he with rfl|rfl
  · have H := A.law (.pind true a b (A.reps v) x.out)
    simp only [holds,atom,↓reduceIte,A.eq,A.app,A.push_env,A.zero,A.succ,A.shr,
      A.env_reps,A.out] at H
    exact H h0 (hs _)
  · have H := A.law (.pind false a b (A.reps v) x.out)
    simp only [holds,atom,Bool.false_eq_true,↓reduceIte,A.le,A.app,A.push_env,A.zero,A.succ,
      A.shr,A.env_reps,A.out] at H
    exact H h0 (hs _)

end
end Diagram

end Calculus

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
