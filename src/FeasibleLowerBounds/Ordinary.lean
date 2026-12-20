module
public import FeasibleLowerBounds.OneSorted

/-! A concrete interpretation of the one-sorted proof system. If a defining equation exceeds its bound, take the minimum. The compiler proves these cases do not occur in its simulated loops. -/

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

namespace Ordinary

def shift (x i : ℕ) := x / 2^i
def smash (x y : ℕ) := 2^(x.size * y.size)

def fold (g : ℕ) (h k : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (x : ℕ) : ℕ :=
  min (b x) (if x = 0 then g else
    let y := x/2
    let r := fold g h k b y
    if x%2 = 0 then h y r else k y r)
termination_by x
decreasing_by omega

def run : {n : ℕ} → T n → Vec ℕ n → ℕ
  | _, .arg i, v => v i
  | _, .zero, _ => 0
  | _, .one, _ => 1
  | _, .add x y, v => run x v + run y v
  | _, .mul x y, v => run x v * run y v
  | _, .len x, v => (run x v).size
  | _, .shr x y, v => shift (run x v) (run y v)
  | _, .smash x y, v => smash (run x v) (run y v)
  | _, .comp a σ, v => run a (fun i => run (σ i) v)
  | _, .limited g h k t, v =>
    let w := fun i => v i.succ
    fold (run g w) (fun y r => run h (push y (push r w)))
      (fun y r => run k (push y (push r w))) (fun x => run t (push x w)) (v 0)

theorem applied (g : T n) (h k : T (n+2)) (t : T (n+1)) (x : ℕ) (v : Vec ℕ n) :
    run (.limited g h k t) (push x v) =
      fold (run g v) (fun y r => run h (push y (push r v)))
        (fun y r => run k (push y (push r v))) (fun z => run t (push z v)) x := by
  simp [run,push]

theorem bounded (g : T n) (h k : T (n+2)) (t : T (n+1)) (v : Vec ℕ (n+1)) :
    run (.limited g h k t) v ≤ run t v := by
  have he : v = push (v 0) (fun i => v i.succ) := by
    funext i
    cases i using Fin.cases <;> simp [push]
  rw [he,applied,fold]
  exact min_le_left _ _

theorem init (g : T n) (h k : T (n+2)) (t : T (n+1)) (v : Vec ℕ n)
    (hl : run g v ≤ run t (push 0 v)) :
    run (.limited g h k t) (push 0 v) = run g v := by
  rw [applied,fold]
  exact min_eq_right hl

theorem even (g : T n) (h k : T (n+2)) (t : T (n+1)) (y : ℕ) (v : Vec ℕ n) (hy : y ≠ 0) :
    let r := run h (push y (push (run (.limited g h k t) (push y v)) v))
    r ≤ run t (push (2*y) v) → run (.limited g h k t) (push (2*y) v) = r := by
  dsimp only
  rw [applied,applied,fold.eq_1 _ _ _ _ (2*y)]
  simp only [show 2*y ≠ 0 by omega,↓reduceIte,show 2*y/2=y by omega,show 2*y%2=0 by omega]
  exact min_eq_right

theorem odd (g : T n) (h k : T (n+2)) (t : T (n+1)) (y : ℕ) (v : Vec ℕ n) :
    let r := run k (push y (push (run (.limited g h k t) (push y v)) v))
    r ≤ run t (push (2*y+1) v) → run (.limited g h k t) (push (2*y+1) v) = r := by
  dsimp only
  rw [applied,applied,fold.eq_1 _ _ _ _ (2*y+1)]
  simp only [show 2*y+1 ≠ 0 by omega,↓reduceIte,show (2*y+1)/2=y by omega,
    show (2*y+1)%2 ≠ 0 by omega]
  exact min_eq_right


theorem more {x : ℕ} (hx : x ≠ 0) : x.size = (shift x 1).size + 1 := by
  have h (d : ℕ) : (shift x 1).size ≤ d ↔ x.size ≤ d+1 := by
    rw [Nat.size_le,Nat.size_le,shift,pow_one,Nat.div_lt_iff_lt_mul (by decide),pow_succ]
  have hp := Nat.size_pos.mpr (Nat.pos_of_ne_zero hx)
  have hl := (h _).mp le_rfl
  have hu := (h (x.size-1)).mpr (by omega)
  omega

def model : Presentation ℕ where
  s := Nat.succ
  az := Nat.add_zero
  asucc := Nat.add_succ
  mz := Nat.mul_zero
  msucc := Nat.mul_succ
  oz := Nat.zero_le
  osucc _ _ := by omega
  ind _ h hs := Nat.rec h hs
  len := Nat.size
  shr := shift
  smash := smash
  first x := by simp [shift]
  digit x i := by
    change shift x i = 2 * shift x (i+1) ∨ shift x i = 2 * shift x (i+1) + 1
    rw [shift,shift,pow_succ,← Nat.div_div_eq_div_mul]
    omega
  empty := rfl
  more := more
  unit := rfl
  double {x} hx := by
    change smash x 1 = 2 * smash (shift x 1) 1
    simp [smash,more hx,pow_succ,mul_comm]
  product x {y} hy := by
    change smash x y = smash x 1 * smash x (shift y 1)
    simp [smash,more hy,Nat.mul_add,pow_add,mul_comm]
  run := run
  arg _ _ := rfl
  zero _ := rfl
  one _ := rfl
  add _ _ _ := rfl
  mul _ _ _ := rfl
  eval_len _ _ := rfl
  eval_shr _ _ _ := rfl
  eval_smash _ _ _ := rfl
  comp _ _ _ := rfl
  bound := bounded
  start := init
  even := even
  odd := odd
  pind a b v E _ hb hs x := by
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases h : x = 0
      · subst x; exact hb
      exact hs x (ih (x/2) (by omega))

theorem consistency : ¬ Calculus.Provable .zero := by
  intro h
  have h' := Calculus.sound h model (fun _ => 0)
  exact Nat.zero_ne_one h'

theorem main {q : ℕ} (hq : 2 ≤ q) (v : Vec ℕ 9) : run (statement q) v = 1 :=
  Calculus.sound (Calculus.main_proof hq) model v

theorem powers (ℓ : ℕ) : ∃ N : ℕ, ∀ v : Vec ℕ 9, run (polynomial ℓ N) v = 1 := by
  obtain ⟨N,h⟩ := Calculus.powers_proof ℓ
  exact ⟨N,Calculus.sound h model⟩

end Ordinary

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
