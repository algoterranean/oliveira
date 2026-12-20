module
public import FeasibleLowerBounds.Ordered

/-! A model of the fragment of Jeřábek's Definitions 2.1–2.2 used by the construction. The carrier has four arbitrary operations and no algebraic typeclass laws. Successor is primitive here. -/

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

abbrev T := Digits.Recursion.Term

structure Presentation (R : Type) [Zero R] [Add R] [Mul R] [LE R] extends Elementary R where
  len : R → R
  shr : R → R → R
  smash : R → R → R
  first : ∀ x, shr x 0 = x
  digit : ∀ x i, shr x i = s (s 0) * shr x (s i) ∨ shr x i = s (s (s 0) * shr x (s i))
  empty : len 0 = 0
  more : ∀ {x}, x ≠ 0 → len x = s (len (shr x (s 0)))
  unit : smash 0 (s 0) = s 0
  double : ∀ {x}, x ≠ 0 → smash x (s 0) = s (s 0) * smash (shr x (s 0)) (s 0)
  product : ∀ x {y}, y ≠ 0 → smash x y = smash x (s 0) * smash x (shr y (s 0))
  run : {n : ℕ} → T n → Vec R n → R
  arg : ∀ {n} (i : Fin n) v, run (.arg i) v = v i
  zero : ∀ {n} (v : Vec R n), run .zero v = 0
  one : ∀ {n} (v : Vec R n), run .one v = s 0
  add : ∀ {n} (a b : T n) v, run (.add a b) v = run a v + run b v
  mul : ∀ {n} (a b : T n) v, run (.mul a b) v = run a v * run b v
  eval_len : ∀ {n} (a : T n) v, run (.len a) v = len (run a v)
  eval_shr : ∀ {n} (a b : T n) v, run (.shr a b) v = shr (run a v) (run b v)
  eval_smash : ∀ {n} (a b : T n) v, run (.smash a b) v = smash (run a v) (run b v)
  comp : ∀ {m n} (a : T m) (σ : Fin m → T n) v,
    run (.comp a σ) v = run a (fun i => run (σ i) v)
  bound : ∀ {n} (g : T n) (h k : T (n+2)) (t : T (n+1)) v,
    run (.limited g h k t) v ≤ run t v
  start : ∀ {n} (g : T n) (h k : T (n+2)) (t : T (n+1)) v,
    run g v ≤ run t (push 0 v) → run (.limited g h k t) (push 0 v) = run g v
  even : ∀ {n} (g : T n) (h k : T (n+2)) (t : T (n+1)) y v, y ≠ 0 →
    let r := run h (push y (push (run (.limited g h k t) (push y v)) v))
    r ≤ run t (push (s (s 0)*y) v) → run (.limited g h k t) (push (s (s 0)*y) v) = r
  odd : ∀ {n} (g : T n) (h k : T (n+2)) (t : T (n+1)) y v,
    let r := run k (push y (push (run (.limited g h k t) (push y v)) v))
    r ≤ run t (push (s (s (s 0)*y)) v) → run (.limited g h k t) (push (s (s (s 0)*y)) v) = r
  pind : ∀ {n} (a b : T (n+1)) (v : Vec R n) (E : R → R → Prop),
    (E = Eq ∨ E = (· ≤ ·)) →
    E (run a (push 0 v)) (run b (push 0 v)) →
    (∀ x, E (run a (push (shr x (s 0)) v)) (run b (push (shr x (s 0)) v)) →
      E (run a (push x v)) (run b (push x v))) →
    ∀ x, E (run a (push x v)) (run b (push x v))

namespace Presentation
variable (P : Presentation R)
noncomputable def base : letI := P.semiring; letI := P.order; Base R :=
  letI := P.semiring
  letI := P.order
  { len := P.len
    shr := P.shr
    smash := P.smash
    succ := fun {x y} => P.discrete x y
    first := P.first
    digit := by
      intro x i
      rw [P.two,show i+1 = P.s i from P.plus_one i,
        show _ + 1 = P.s (P.s (P.s 0) * P.shr x (P.s i)) from P.plus_one _]
      exact P.digit x i
    empty := P.empty
    more := by
      intro x hx
      exact (P.more hx).trans (P.plus_one _).symm
    start := P.unit
    double := by
      intro x hx
      rw [P.two]
      exact P.double hx
    product := P.product }

noncomputable def model : letI := P.semiring; letI := P.order; Recursion.Model P.base :=
  letI := P.semiring
  letI := P.order
  { run := P.run
    arg := P.arg
    zero := P.zero
    one := P.one
    add := P.add
    mul := P.mul
    len := P.eval_len
    shr := P.eval_shr
    smash := P.eval_smash
    comp := P.comp
    bound := P.bound
    start := P.start
    even := by
      intro n g h k t y v hy
      rw [P.two]
      exact P.even g h k t y v hy
    odd := by
      intro n g h k t y v
      rw [P.two,show P.s (P.s 0) * y + 1 = _ from P.plus_one _]
      exact P.odd g h k t y v
    pind := by
      intro n a b v E he h0 hs
      apply P.pind a b v E he h0
      intro x ih
      by_cases hx : x = 0
      · subst x; exact h0
      · exact hs x hx ih }


theorem main {q : ℕ} (hq : 2 ≤ q) (v : Vec R 9) : P.run (statement q) v = P.s 0 := by
  let _ := P.semiring
  let _ := P.order
  let _ := P.strict
  let _ := P.canonical
  let _ := P.difference
  let _ := P.ordered
  exact Recursion.main P.model hq v

theorem powers (ℓ : ℕ) :
    ∃ N : ℕ, ∀ {S : Type} [Zero S] [Add S] [Mul S] [LE S]
      (A : Presentation S) (v : Vec S 9), A.run (polynomial ℓ N) v = A.s 0 := by
  obtain ⟨N,h⟩ := Recursion.powers ℓ
  refine ⟨N,?_⟩
  intro S _ _ _ _ A v
  let _ := A.semiring
  let _ := A.order
  let _ := A.strict
  let _ := A.canonical
  let _ := A.difference
  let _ := A.ordered
  exact h A.model v

end Presentation

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
