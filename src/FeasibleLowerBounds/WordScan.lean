module
public import FeasibleLowerBounds.WordLaws

/-! Two word loops. One builds the truth table of a test below a marker, the other returns the first satisfying marker or the bound. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Probe
open Classical
noncomputable section

def lift : Vec (Expr (n+2)) (n+1) := push (.var 0) (fun i => .var i.succ.succ)
def test (p : Test (n+1)) := Test.subst p lift
def next : Expr (n+1) := .add (.var 0) .one
def build (p : Test (n+1)) : Expr (n+2) := .put (.var 0) (.var 1) (test p)
def advance (p : Test (n+1)) : Expr (n+2) :=
  .cond (.and (.eq (.var 1) (.var 0)) (.not (test p))) (.add (.var 0) .one) (.var 1)

def table (p : Test (n+1)) (b : Expr n) := Expr.loop .zero (build p) next b idArgs
def first (p : Test (n+1)) (b : Expr n) := Expr.loop .zero (advance p) next b idArgs

variable (A : Ops.{0}) (p : Test (n+1)) (ρ : Vec A.W n)
def fill (x : A.W) := A.loop .zero (build p) next x ρ
def find (x : A.W) := A.loop .zero (advance p) next x ρ

theorem test_spec (i y : A.W) :
    (test p).holds A (push i (push y ρ)) ↔ p.holds A (push i ρ) := by
  have he : (fun j => (lift j).eval A (push i (push y ρ))) = push i ρ := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => simp [lift,push,Expr.eval]
  rw [test,Test.holds,he]

theorem table_spec (b : Expr n) : (table p b).eval A ρ = fill A p ρ (b.eval A ρ) := rfl
theorem first_spec (b : Expr n) : (first p b).eval A ρ = find A p ρ (b.eval A ρ) := rfl

variable {A} (L : Laws A)
include L

theorem fill_base : fill A p ρ A.zero = A.zero := L.base _ _ _ _
theorem find_base : find A p ρ A.zero = A.zero := L.base _ _ _ _

theorem fill_step {x j : A.W} (hx : A.tag x) (hj : A.tag j) :
    A.bit (fill A p ρ (A.next x)) j ↔ A.lt j (A.next x) ∧
      ((A.lt j x ∧ A.bit (fill A p ρ x) j) ∨ (j = x ∧ p.holds A (push x ρ))) := by
  rw [fill,L.iteration _ _ _ hx]
  change A.bit (A.clip (A.next x) ((build p).eval A (push x (push (fill A p ρ x) ρ)))) j ↔ _
  rw [L.clip_bit (L.next hx) hj,build,Expr.eval,test_spec]
  exact and_congr Iff.rfl (L.put_bit hx hj _ _)

theorem find_step {x : A.W} (hx : A.tag x) :
    find A p ρ (A.next x) = A.clip (A.next x)
      (if find A p ρ x = x ∧ ¬p.holds A (push x ρ) then A.next x else find A p ρ x) := by
  rw [find,L.iteration _ _ _ hx]
  change A.clip (A.next x) ((advance p).eval A (push x (push (find A p ρ x) ρ))) = _
  rw [advance,Expr.eval]
  simp only [Test.holds,Expr.eval]
  have h := test_spec A p ρ x (find A p ρ x)
  apply congrArg (A.clip (A.next x))
  have he {P Q : Prop} {dp : Decidable P} {dq : Decidable Q} {a b : A.W} (hh : P ↔ Q) :
      @ite _ P dp a b = @ite _ Q dq a b := by
    cases propext hh
    have := Subsingleton.elim dp dq
    rw [this]
  apply he
  exact and_congr Iff.rfl h.not


def head0 : Expr (n+2) := .var 0
def head1 : Expr (n+2) := .var 1
def rest : Vec (Expr (n+2)) n := fun i => .var i.succ.succ

def reads (p : Test (n+1)) : Test (n+2) :=
  .iff (.bit (.loop .zero (build p) next head0 rest) head1)
    (.and (.lt head1 head0) (.subst p ups))

omit L in
theorem rest_spec (x j : A.W) :
    (fun i => (rest i).eval A (push x (push j ρ))) = ρ := by
  funext i
  simp [rest,push,Expr.eval]

omit L in
theorem reads_spec (x j : A.W) : (reads p).holds A (push x (push j ρ)) ↔
    (A.bit (fill A p ρ x) j ↔ A.lt j x ∧ p.holds A (push j ρ)) := by
  rw [reads,Test.iff_spec,Test.holds,Expr.eval,rest_spec,Test.holds,Test.holds,eval_ups]
  rfl

theorem comprehension {b j : A.W} (hb : A.tag b) (hj : A.tag j) :
    A.bit (fill A p ρ b) j ↔ A.lt j b ∧ p.holds A (push j ρ) := by
  apply (reads_spec p ρ b j).mp
  refine L.on_markers (reads p) (push j ρ) ?_ ?_ b hb
  · rw [reads_spec,fill_base p ρ L]
    constructor
    · intro h
      have h₀ := L.below A.zero hj h
      rw [show A.mark A.zero = A.zero from L.empty] at h₀
      exact (L.lt_zero hj h₀).elim
    exact fun h => (L.lt_zero hj h.1).elim
  intro x hx ih
  rw [reads_spec] at ih
  rw [reads_spec,fill_step p ρ L hx hj,ih]
  constructor
  · rintro ⟨hl,⟨_,_,hp⟩|⟨rfl,hp⟩⟩ <;> exact ⟨hl,hp⟩
  rintro ⟨hl,hp⟩
  refine ⟨hl,?_⟩
  by_cases he : j = x
  · exact .inr ⟨he,he ▸ hp⟩
  have hlt : A.lt j x := ⟨(L.before hj hx).mpr hl,he⟩
  exact .inl ⟨hlt,hlt,hp⟩


def found (p : Test (n+1)) : Test (n+2) :=
  let y := Expr.loop .zero (advance p) next head0 rest
  .and (.eq (.mark y) y) (.and (.le y head0)
    (.and (.imp (.lt y head0) (.subst p (push y rest)))
      (.imp (.lt head1 y) (.not (.subst p ups)))))

def good (x j y : A.W) :=
  A.tag y ∧ A.le y x ∧ (A.lt y x → p.holds A (push y ρ)) ∧
    (A.lt j y → ¬p.holds A (push j ρ))

omit L in
theorem eval_push {m k : ℕ} (a : Expr m) (σ : Vec (Expr m) k) (η : Vec A.W m) :
    (fun i => ((push a σ) i).eval A η) = push (a.eval A η) (fun i => (σ i).eval A η) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [push]

omit L in
theorem found_spec (x j : A.W) : (found p).holds A (push x (push j ρ)) ↔
    good p ρ x j (find A p ρ x) := by
  simp only [found,Test.holds,eval_push,Expr.eval,rest_spec,eval_ups]
  rfl

theorem minimum {b j : A.W} (hb : A.tag b) (hj : A.tag j) :
    good p ρ b j (find A p ρ b) := by
  apply (found_spec p ρ b j).mp
  refine L.on_markers (found p) (push j ρ) ?_ ?_ b hb
  · rw [found_spec,find_base p ρ L]
    exact ⟨L.empty,L.refl L.empty,fun h => (h.2 rfl).elim,fun h => (L.lt_zero hj h).elim⟩
  intro x hx ih
  rw [found_spec] at ih
  rw [found_spec,find_step p ρ L hx]
  obtain ⟨hy,hl,hs,hm⟩ := ih
  split
  next h =>
    have ht := L.next hx
    rw [L.clip_eq ht (by rw [show A.mark (A.next x) = A.next x from ht]; exact L.refl ht)]
    refine ⟨ht,L.refl ht,fun hi => (hi.2 rfl).elim,fun hi => ?_⟩
    by_cases he : j = x
    · rw [he]; exact h.2
    rw [h.1] at hm
    exact hm ⟨(L.before hj hx).mpr hi,he⟩
  next h =>
    have ht := (L.before hy hx).mp hl
    rw [L.clip_eq (L.next hx) (by rw [show A.mark (find A p ρ x) = find A p ρ x from hy]; exact ht.1)]
    refine ⟨hy,ht.1,fun _ => ?_,hm⟩
    by_cases he : find A p ρ x = x
    · rw [he]; exact Classical.byContradiction fun hn => h ⟨he,hn⟩
    exact hs ⟨hl,he⟩

end
end Probe

end Word

end Internal
end FeasibleLowerBounds
