module
public import FeasibleLowerBounds.WordResult

/-! The ordinary word interpretation. A marker of length d is the natural number with d low bits set. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace BinaryWord
noncomputable section
open Classical

def unary (d : ℕ) := 2^d - 1
def marker (x : ℕ) := unary x.size
def plus (x y : ℕ) := unary (x.size + y.size)
def times (x y : ℕ) := unary (x.size * y.size)
def clip (b X : ℕ) := X % 2^b.size
def put (i X : ℕ) (p : Prop) := if p then (clip i X ||| 2^i.size) else clip i X

def fold (g : ℕ) (h : ℕ → ℕ → ℕ) (t : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = 0 then g else
    let i := marker (x/2)
    clip (t i) (h i (fold g h t (x/2)))
termination_by x
decreasing_by omega

mutual
def run : {n : ℕ} → Expr n → Vec ℕ n → ℕ
  | _, .var i, ρ => ρ i
  | _, .zero, _ => 0
  | _, .one, _ => 1
  | _, .mark x, ρ => marker (run x ρ)
  | _, .drop x, ρ => run x ρ / 2
  | _, .add x y, ρ => plus (run x ρ) (run y ρ)
  | _, .mul x y, ρ => times (run x ρ) (run y ρ)
  | _, .clip x y, ρ => clip (run x ρ) (run y ρ)
  | _, .put x y p, ρ => put (run x ρ) (run y ρ) (check p ρ)
  | _, .cond p x y, ρ => if check p ρ then run x ρ else run y ρ
  | _, .subst f σ, ρ => run f (fun i => run (σ i) ρ)
  | _, .loop g h t x σ, ρ =>
    let η := fun i => run (σ i) ρ
    fold (run g η) (fun i y => run h (push i (push y η))) (fun i => run t (push i η)) (run x ρ)
def check : {n : ℕ} → Test n → Vec ℕ n → Prop
  | _, .eq x y, ρ => run x ρ = run y ρ
  | _, .le x y, ρ => (run x ρ).size ≤ (run y ρ).size
  | _, .bit x y, ρ => (run x ρ).testBit (run y ρ).size = true
  | _, .not p, ρ => ¬check p ρ
  | _, .and p q, ρ => check p ρ ∧ check q ρ
  | _, .or p q, ρ => check p ρ ∨ check q ρ
  | _, .imp p q, ρ => check p ρ → check q ρ
  | _, .subst p σ, ρ => check p (fun i => run (σ i) ρ)
end

def loop (g : Expr n) (h : Expr (n+2)) (t : Expr (n+1)) (x : ℕ) (ρ : Vec ℕ n) :=
  fold (run g ρ) (fun i y => run h (push i (push y ρ))) (fun i => run t (push i ρ)) x

abbrev ops : Ops where
  W := ℕ
  zero := 0
  one := 1
  mark := marker
  drop x := x/2
  add := plus
  mul := times
  le x y := x.size ≤ y.size
  bit X i := X.testBit i.size
  clip := clip
  put := put
  loop := loop

mutual
theorem run_spec {n : ℕ} (e : Expr n) (ρ : Vec ℕ n) : e.eval ops ρ = run e ρ := by
  match e with
  | .var _ | .zero | .one => rfl
  | .mark x => exact congrArg marker (run_spec x ρ)
  | .drop x => exact congrArg (fun a : ℕ => a/2) (run_spec x ρ)
  | .add x y => exact congrArg₂ plus (run_spec x ρ) (run_spec y ρ)
  | .mul x y => exact congrArg₂ times (run_spec x ρ) (run_spec y ρ)
  | .clip x y => exact congrArg₂ clip (run_spec x ρ) (run_spec y ρ)
  | .put x y p =>
    rw [Expr.eval,run,run_spec x ρ,run_spec y ρ,propext (check_spec p ρ)]
  | .cond p x y =>
    rw [Expr.eval,run,run_spec x ρ,run_spec y ρ]
    exact if_congr (check_spec p ρ) rfl rfl
  | .subst f σ =>
    rw [Expr.eval,run,run_spec f,funext (fun i => run_spec (σ i) ρ)]
  | .loop g h t x σ =>
    rw [Expr.eval,run,run_spec x ρ,funext (fun i => run_spec (σ i) ρ)]
    rfl

theorem check_spec {n : ℕ} (p : Test n) (ρ : Vec ℕ n) : p.holds ops ρ ↔ check p ρ := by
  match p with
  | .eq x y | .bit x y | .le x y => rw [Test.holds,run_spec x,run_spec y]; rfl
  | .not p => exact not_congr (check_spec p ρ)
  | .and p q => exact and_congr (check_spec p ρ) (check_spec q ρ)
  | .or p q => exact or_congr (check_spec p ρ) (check_spec q ρ)
  | .imp p q => exact imp_congr (check_spec p ρ) (check_spec q ρ)
  | .subst p σ =>
    rw [Test.holds,check,check_spec p,funext (fun i => run_spec (σ i) ρ)]
end


theorem usize (d : ℕ) : (unary d).size = d := by
  have hp := Nat.two_pow_pos d
  apply Nat.le_antisymm (Nat.size_le.mpr (show unary d < 2^d by unfold unary; omega))
  cases d with
  | zero => exact Nat.zero_le _
  | succ d =>
    apply Nat.lt_size.mpr
    rw [unary,Nat.pow_succ]
    have := Nat.two_pow_pos d
    omega

theorem half (d : ℕ) : unary (d+1) / 2 = unary d := by
  rw [unary,unary,Nat.pow_succ]; omega

theorem canonical (d : ℕ) : ops.tag (unary d) := by
  change unary (unary d).size = unary d
  rw [usize]

theorem tag_eq {x y : ℕ} (hx : ops.tag x) (hy : ops.tag y) : x = y ↔ x.size = y.size :=
  ⟨congrArg Nat.size,fun e => (show unary x.size = x from hx).symm.trans
    ((congrArg unary e).trans hy)⟩

theorem lt_eq {x y : ℕ} (hx : ops.tag x) (hy : ops.tag y) : ops.lt x y ↔ x.size < y.size := by
  change x.size ≤ y.size ∧ x ≠ y ↔ _
  rw [Ne,tag_eq hx hy]; omega

theorem next_eq (x : ℕ) : ops.next x = unary (x.size + 1) := rfl

theorem decompose {x : ℕ} (hx : ops.tag x) (hn : x ≠ 0) : ∃ d, x = unary (d+1) := by
  have h := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
  exact ⟨x.size-1,by rw [Nat.sub_add_cancel h]; exact Eq.symm hx⟩

theorem clip_at {b i : ℕ} (hb : ops.tag b) (hi : ops.tag i) (X : ℕ) :
    ops.bit (ops.clip b X) i ↔ ops.lt i b ∧ ops.bit X i := by
  rw [lt_eq hi hb]
  change (X % 2^b.size).testBit i.size = true ↔ i.size < b.size ∧ X.testBit i.size = true
  simp

theorem put_at {i j : ℕ} (hi : ops.tag i) (hj : ops.tag j) (X : ℕ) (p : Prop) :
    ops.bit (ops.put i X p) j ↔ (ops.lt j i ∧ ops.bit X j) ∨ (j = i ∧ p) := by
  rw [lt_eq hj hi,tag_eq hj hi]
  change (put i X p).testBit j.size = true ↔
    (j.size < i.size ∧ X.testBit j.size = true) ∨ j.size = i.size ∧ p
  by_cases h : p <;> simp [put,h,clip,Nat.testBit_or,Nat.testBit_two_pow]
  exact or_congr Iff.rfl eq_comm

end
end BinaryWord

end Word

end Internal
end FeasibleLowerBounds
