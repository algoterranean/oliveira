module
public import FeasibleLowerBounds.Limited

/-! Compile every word expression and every open test to one numeric term. The program of a loop refers only to the compiled subprograms. -/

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
variable {B : Base R} (M : Interpretation B)


mutual
def value : {n : ℕ} → Expr n → Code n
  | _, .var i => .arg i
  | _, .zero => .zero
  | _, .one => .one
  | _, .mark x => .mark (value x)
  | _, .drop x => .half (value x)
  | _, .add x y => .plus (value x) (value y)
  | _, .mul x y => .times (value x) (value y)
  | _, .clip b x => .clip (value b) (value x)
  | _, .put i x p => .put (value i) (value x) (test p)
  | _, .cond p x y => .choose (test p) (value x) (value y)
  | _, .subst x σ => .comp (value x) (fun i => value (σ i))
  | _, .loop g h t x σ => .comp (.loop (value g) (value h) (value t))
      (push (value x) (fun i => value (σ i)))

def test : {n : ℕ} → Test n → Code n
  | _, .eq x y => .equal (value x) (value y)
  | _, .le x y => .branch (.len (value x)) (.len (value y)) .one .zero
  | _, .bit x i => .bit (value x) (value i)
  | _, .not p => .choose (test p) .zero .one
  | _, .and p q => .choose (test p) (test q) .zero
  | _, .or p q => .choose (test p) .one (test q)
  | _, .imp p q => .choose (test p) (test q) .one
  | _, .subst p σ => .comp (test p) (fun i => value (σ i))
end

namespace Interpretation
open Classical

noncomputable abbrev ops : Ops where
  W := R
  zero := 0
  one := 1
  mark := mark B
  drop := half B
  add := plus B
  mul := times B
  le x y := B.len x ≤ B.len y
  bit := bit B
  clip := clip B
  put := put B
  loop g h t x v := M.run (.loop (value g) (value h) (value t)) (push x v)

theorem run_put (i x p : Code n) (v : Vec R n) :
    M.run (.put i x p) v = put B (M.run i v) (M.run x v) (M.run p v = 1) := by
  rw [Code.put,M.choose,M.add,M.run_clip,Code.scale,M.smash,M.one]
  unfold put
  split_ifs <;> rfl

theorem run_bit (x i : Code n) (v : Vec R n) :
    M.run (.bit x i) v = 1 ↔ bit B (M.run x v) (M.run i v) := by
  simp [Code.bit,M.equal,M.shr,M.add,M.len,M.one,M.mul,one_add_one_eq_two,bit,odd]

mutual
theorem value_spec {n : ℕ} (e : Expr n) (v : Vec R n) : M.run (value e) v = e.eval M.ops v := by
  match e with
  | .var i => exact M.arg i v
  | .zero => exact M.zero v
  | .one => exact M.one v
  | .mark x => rw [value,M.run_mark,value_spec x]; rfl
  | .drop x => rw [value,Code.half,M.shr,M.one,value_spec x]; rfl
  | .add x y =>
    simp only [value,Code.plus,Code.scale,M.sub,M.mul,M.smash,M.one,value_spec x,value_spec y]
    rfl
  | .mul x y => rw [value,Code.times,M.sub,M.smash,M.one,value_spec x,value_spec y]; rfl
  | .clip b x => rw [value,M.run_clip,value_spec b,value_spec x]; rfl
  | .put i x p =>
    rw [value,M.run_put,value_spec i,value_spec x,propext (test_spec p v)]
    rfl
  | .cond p x y =>
    rw [value,M.choose,value_spec x,value_spec y,Expr.eval]
    exact if_congr (test_spec p v) rfl rfl
  | .subst x σ =>
    rw [value,M.comp,value_spec x,funext (fun i => value_spec (σ i) v)]
    rfl
  | .loop g h t x σ =>
    rw [value,M.comp,M.run_push,value_spec x,funext (fun i => value_spec (σ i) v)]
    rfl

theorem test_spec {n : ℕ} (p : Test n) (v : Vec R n) :
    M.run (test p) v = 1 ↔ p.holds M.ops v := by
  match p with
  | .eq x y =>
    rw [test,M.equal,value_spec x,value_spec y,Test.holds]
    simp
  | .le x y =>
    rw [test,M.branch,M.len,M.len,M.one,M.zero,value_spec x,value_spec y,Test.holds]
    simp [ops]
  | .bit x i =>
    rw [test,M.run_bit,value_spec x,value_spec i]; rfl
  | .not p =>
    rw [test,M.choose,M.zero,M.one,Test.holds,← test_spec p]
    split <;> simp_all
  | .and p q =>
    rw [test,M.choose,M.zero,Test.holds,← test_spec p,← test_spec q]
    split <;> simp_all
  | .or p q =>
    rw [test,M.choose,M.one,Test.holds,← test_spec p,← test_spec q]
    split <;> simp_all
  | .imp p q =>
    rw [test,M.choose,M.one,Test.holds,← test_spec p,← test_spec q]
    split <;> simp_all
  | .subst p σ =>
    rw [test,M.comp,test_spec p,funext (fun i => value_spec (σ i) v)]
    rfl
end

end Interpretation

end Digits

end Word

end Internal
end FeasibleLowerBounds
