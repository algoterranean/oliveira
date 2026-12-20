module
public import FeasibleLowerBounds.NumericResult

/-! Single-sorted terms using the basic numeric symbols, composition and the two guarded branches of recursion on notation from Jeřábek, Definition 2.2. The only instances of PIND needed below are atomic. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Digits
set_option linter.unusedSectionVars false
variable {R : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [_root_.Sub R] [OrderedSub R]

namespace Recursion

inductive Term : ℕ → Type where
  | arg {n : ℕ} : Fin n → Term n
  | zero {n : ℕ} : Term n
  | one {n : ℕ} : Term n
  | add {n : ℕ} : Term n → Term n → Term n
  | mul {n : ℕ} : Term n → Term n → Term n
  | len {n : ℕ} : Term n → Term n
  | shr {n : ℕ} : Term n → Term n → Term n
  | smash {n : ℕ} : Term n → Term n → Term n
  | comp {m n : ℕ} : Term m → (Fin m → Term n) → Term n
  | limited {n : ℕ} : Term n → Term (n+2) → Term (n+2) → Term (n+1) → Term (n+1)

variable {B : Base R}

structure Model (B : Base R) where
  run : {n : ℕ} → Term n → Vec R n → R
  arg : ∀ {n} (i : Fin n) v, run (.arg i) v = v i
  zero : ∀ {n} (v : Vec R n), run .zero v = 0
  one : ∀ {n} (v : Vec R n), run .one v = 1
  add : ∀ {n} (a b : Term n) v, run (.add a b) v = run a v + run b v
  mul : ∀ {n} (a b : Term n) v, run (.mul a b) v = run a v * run b v

  len : ∀ {n} (a : Term n) v, run (.len a) v = B.len (run a v)
  shr : ∀ {n} (a b : Term n) v, run (.shr a b) v = B.shr (run a v) (run b v)
  smash : ∀ {n} (a b : Term n) v, run (.smash a b) v = B.smash (run a v) (run b v)
  comp : ∀ {m n} (a : Term m) (σ : Fin m → Term n) v,
    run (.comp a σ) v = run a (fun i => run (σ i) v)
  bound : ∀ {n} (g : Term n) (h k : Term (n+2)) (t : Term (n+1)) v,
    run (.limited g h k t) v ≤ run t v
  start : ∀ {n} (g : Term n) (h k : Term (n+2)) (t : Term (n+1)) v,
    run g v ≤ run t (push 0 v) → run (.limited g h k t) (push 0 v) = run g v
  even : ∀ {n} (g : Term n) (h k : Term (n+2)) (t : Term (n+1)) y v, y ≠ 0 →
    let r := run h (push y (push (run (.limited g h k t) (push y v)) v))
    r ≤ run t (push (2*y) v) → run (.limited g h k t) (push (2*y) v) = r
  odd : ∀ {n} (g : Term n) (h k : Term (n+2)) (t : Term (n+1)) y v,
    let r := run k (push y (push (run (.limited g h k t) (push y v)) v))
    r ≤ run t (push (2*y+1) v) → run (.limited g h k t) (push (2*y+1) v) = r
  pind : ∀ {n} (a b : Term (n+1)) (v : Vec R n) (E : R → R → Prop),
    (E = Eq ∨ E = (· ≤ ·)) →
    E (run a (push 0 v)) (run b (push 0 v)) →
    (∀ x, x ≠ 0 → E (run a (push (half B x) v)) (run b (push (half B x) v)) →
      E (run a (push x v)) (run b (push x v))) →
    ∀ x, E (run a (push x v)) (run b (push x v))

namespace Model
variable (J : Model B)
theorem step (g : Term n) (h : Term (n+2)) (t : Term (n+1)) (x : R) (v : Vec R n) (hx : x ≠ 0) :
    let y := half B x
    let r := J.run h (push y (push (J.run (.limited g h h t) (push y v)) v))
    r ≤ J.run t (push x v) → J.run (.limited g h h t) (push x v) = r := by
  generalize hy : half B x = y
  have hc := B.cases x
  rw [hy] at hc
  rcases hc with he|he
  · subst x
    exact J.even g h h t y v (fun e => hx (by rw [e,mul_zero]))
  · subst x
    exact J.odd g h h t y v

end Model

end Recursion

end Digits

end Word

end Internal
end FeasibleLowerBounds
