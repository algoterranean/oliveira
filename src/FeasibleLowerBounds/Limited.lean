module
public import FeasibleLowerBounds.Parameter

/-! The loop state is bounded by its initial value plus the scale of the permitted output width. Both guarded recursion equations are discharged uniformly. -/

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


namespace Code

def skip : Fin n → Code (n+1) := fun i => .arg i.succ
def twice : Fin n → Code (n+2) := fun i => .arg i.succ.succ

def body (h : Code (n+2)) (t : Code (n+1)) : Code (n+2) :=
  .clip (.comp t (push (.mark (.arg 0)) twice))
    (.comp h (push (.mark (.arg 0)) skip))

def limit (g : Code n) (t : Code (n+1)) : Code (n+1) :=
  .add (.comp g skip) (.scale (.comp t (push (.mark (.half (.arg 0))) skip)))

def loop (g : Code n) (h : Code (n+2)) (t : Code (n+1)) :=
  limited g (body h t) (limit g t)

end Code

namespace Interpretation

theorem run_clip (b x : Code n) (v : Vec R n) :
    M.run (.clip b x) v = clip B (M.run b v) (M.run x v) := by
  simp only [Code.clip,Code.scale,M.sub,M.mul,M.shr,M.smash,M.one,M.len]
  rfl

theorem run_mark (x : Code n) (v : Vec R n) :
    M.run (.mark x) v = mark B (M.run x v) := by
  rw [Code.mark,Code.scale,M.sub,M.smash,M.one]
  rfl

theorem run_push (a : Code k) (σ : Fin n → Code k) (v : Vec R k) :
    (fun i => M.run (push a σ i) v) = push (M.run a v) (fun i => M.run (σ i) v) := by
  funext i
  cases i using Fin.cases <;> simp [push]

theorem skip (x : R) (v : Vec R n) :
    (fun i => M.run (Code.skip i) (push x v)) = v := by
  funext i
  simp [Code.skip,push,M.arg]

theorem twice (x y : R) (v : Vec R n) :
    (fun i => M.run (Code.twice i) (push x (push y v))) = v := by
  funext i
  simp [Code.twice,push,M.arg]

theorem body (h : Code (n+2)) (t : Code (n+1)) (x z : R) (v : Vec R n) :
    M.run (.body h t) (push x (push z v)) =
    clip B (M.run t (push (mark B x) v)) (M.run h (push (mark B x) (push z v))) := by
  rw [Code.body,M.run_clip,M.comp,M.comp,M.run_push,M.run_push,M.skip,M.twice,
    M.run_mark,M.arg]
  rfl

theorem limit (g : Code n) (t : Code (n+1)) (x : R) (v : Vec R n) :
    M.run (.limit g t) (push x v) =
    M.run g v + scale B (M.run t (push (mark B (half B x)) v)) := by
  rw [Code.limit,M.add,M.comp,M.skip,Code.scale,M.smash,M.one,M.comp,M.run_push,
    M.skip,M.run_mark,Code.half,M.shr,M.one,M.arg]
  rfl

theorem init (g : Code n) (h : Code (n+2)) (t : Code (n+1)) (v : Vec R n) :
    M.run (.loop g h t) (push 0 v) = M.run g v := by
  apply M.start
  rw [M.limit]
  exact le_self_add

theorem update (g : Code n) (h : Code (n+2)) (t : Code (n+1)) (x : R) (v : Vec R n)
    (hx : x ≠ 0) :
    let i := mark B (half B x)
    M.run (.loop g h t) (push x v) = clip B (M.run t (push i v))
      (M.run h (push i (push (M.run (.loop g h t) (push (half B x) v)) v))) := by
  dsimp only
  rw [← M.body]
  apply M.step _ _ _ x v hx
  rw [M.body,M.limit]
  exact (Induction.clip_lt M.induction _ _).le.trans le_add_self

end Interpretation

end Digits

end Word

end Internal
end FeasibleLowerBounds
