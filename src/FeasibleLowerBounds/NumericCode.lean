module
public import FeasibleLowerBounds.Residue

/-! A single-sorted target for the translation. Recursion uses a numeric bound and equations guarded by that bound. The two nonzero branches use the same step. -/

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

/-- No marker, bit, clip, loop or formula constructors. Comparison and truncated
subtraction are included as primitive definitions at this stage. -/
inductive Code : ℕ → Type where
  | arg {n : ℕ} : Fin n → Code n
  | zero {n : ℕ} : Code n
  | one {n : ℕ} : Code n
  | add {n : ℕ} : Code n → Code n → Code n
  | mul {n : ℕ} : Code n → Code n → Code n
  | sub {n : ℕ} : Code n → Code n → Code n
  | len {n : ℕ} : Code n → Code n
  | shr {n : ℕ} : Code n → Code n → Code n
  | smash {n : ℕ} : Code n → Code n → Code n
  | branch {n : ℕ} : Code n → Code n → Code n → Code n → Code n
  | comp {m n : ℕ} : Code m → (Fin m → Code n) → Code n
  | limited {n : ℕ} : Code n → Code (n+2) → Code (n+1) → Code (n+1)

variable {B : Base R}

structure Interpretation (B : Base R) where
  run : {n : ℕ} → Code n → Vec R n → R
  arg : ∀ {n} (i : Fin n) v, run (.arg i) v = v i
  zero : ∀ {n} (v : Vec R n), run .zero v = 0
  one : ∀ {n} (v : Vec R n), run .one v = 1
  add : ∀ {n} (a b : Code n) v, run (.add a b) v = run a v + run b v
  mul : ∀ {n} (a b : Code n) v, run (.mul a b) v = run a v * run b v
  sub : ∀ {n} (a b : Code n) v, run (.sub a b) v = run a v - run b v
  len : ∀ {n} (a : Code n) v, run (.len a) v = B.len (run a v)
  shr : ∀ {n} (a b : Code n) v, run (.shr a b) v = B.shr (run a v) (run b v)
  smash : ∀ {n} (a b : Code n) v, run (.smash a b) v = B.smash (run a v) (run b v)
  branch : ∀ {n} (a b c d : Code n) v,
    run (.branch a b c d) v = if run a v ≤ run b v then run c v else run d v
  comp : ∀ {m n} (a : Code m) (σ : Fin m → Code n) v,
    run (.comp a σ) v = run a (fun i => run (σ i) v)
  bound : ∀ {n} (g : Code n) (h : Code (n+2)) (t : Code (n+1)) v,
    run (.limited g h t) v ≤ run t v
  start : ∀ {n} (g : Code n) (h : Code (n+2)) (t : Code (n+1)) v,
    run g v ≤ run t (push 0 v) → run (.limited g h t) (push 0 v) = run g v
  step : ∀ {n} (g : Code n) (h : Code (n+2)) (t : Code (n+1)) x v, x ≠ 0 →
    let y := half B x
    let r := run h (push y (push (run (.limited g h t) (push y v)) v))
    r ≤ run t (push x v) → run (.limited g h t) (push x v) = r
  pind : ∀ {n} (p : Code (n+1)) (v : Vec R n), run p (push 0 v) = 1 →
    (∀ x, x ≠ 0 → run p (push (half B x) v) = 1 → run p (push x v) = 1) →
    ∀ x, run p (push x v) = 1

namespace Code
def equal (x y : Code n) := branch x y (branch y x one zero) zero
def choose (p x y : Code n) := branch p one (branch one p x y) y
def scale (x : Code n) := smash x one
def half (x : Code n) := shr x one
def mark (x : Code n) := sub (scale x) one
def plus (x y : Code n) := sub (mul (scale x) (scale y)) one
def times (x y : Code n) := sub (smash x y) one
def clip (i x : Code n) := sub x (mul (shr x (len i)) (scale i))
def bit (x i : Code n) :=
  equal (shr x (len i)) (add (mul (add one one) (shr x (add (len i) one))) one)
def put (i x p : Code n) := choose p (add (clip i x) (scale i)) (clip i x)
end Code

end Digits

end Word

end Internal
end FeasibleLowerBounds
