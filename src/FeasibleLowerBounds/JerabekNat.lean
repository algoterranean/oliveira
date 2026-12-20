module
public import FeasibleLowerBounds.JerabekConsequence

/-!
A standard first-order interpretation. Each recursion symbol uses the numeric minimum when the
bound would be exceeded. The axioms only require the guarded equations.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

namespace Standard

def basic : {n : ℕ} → Basic n → Vec ℕ n → ℕ
  | _, .zero, _ => 0
  | _, .succ, v => Nat.succ (v 0)
  | _, .plus, v => v 0 + v 1
  | _, .times, v => v 0 * v 1
  | _, .length, v => (v 0).size
  | _, .shift, v => Ordinary.shift (v 0) (v 1)
  | _, .smash, v => Ordinary.smash (v 0) (v 1)

mutual
def fn : {n : ℕ} → Symbol n → Vec ℕ n → ℕ
  | _, .base f, v => basic f v
  | _, .name a, v => term a v
  | _, @Symbol.recursion n g h k b, v =>
    let w : Vec ℕ n := Fin.init v
    Ordinary.fold (fn g w) (fun y r => fn h (last (last w y) r))
      (fun y r => fn k (last (last w y) r)) (fun y => fn b (last w y)) (v (Fin.last n))

def term : {n : ℕ} → Body n → Vec ℕ n → ℕ
  | _, .var i, v => v i
  | _, .app f t, v => fn f (fun i => term (t i) v)
end

def rel : {n : ℕ} → Relation n → Vec ℕ n → Prop
  | _, .le, v => v 0 ≤ v 1

scoped instance structureNat : L.Structure ℕ where
  funMap := fn
  RelMap := rel

theorem term_eval (a : Body n) (v : Vec ℕ n) : term a v = a.eval v := by
  match a with
  | .var _ => rfl
  | .app f t => exact congrArg (fn f) (funext fun i => term_eval (t i) v)

theorem name (a : Body n) (v : Vec ℕ n) : op (.name a) v = a.eval v :=
  term_eval a v

variable (g : Symbol n) (h k : Symbol (n+2)) (b : Symbol (n+1))
local notation "f" => Symbol.recursion g h k b

theorem application (w : Vec ℕ n) (x : ℕ) :
    op f (last w x) = Ordinary.fold (op g w)
      (fun y r => op h (last (last w y) r)) (fun y r => op k (last (last w y) r))
      (fun y => op b (last w y)) x := by
  change fn _ _ = _
  simp only [fn,last,Fin.init_snoc,Fin.snoc_last]
  rfl

theorem split (v : Vec ℕ (n+1)) : ∃ w x, v = last (n := n) w x :=
  ⟨Fin.init v,v (Fin.last n),(Fin.snoc_init_self v).symm⟩

theorem bound (v : Vec ℕ (n+1)) : op f v ≤ op b v := by
  obtain ⟨w,x,rfl⟩ := split v
  rw [application,Ordinary.fold]
  exact min_le_left _ _

theorem initial (v : Vec ℕ n) (hl : op g v ≤ op b (last v 0)) :
    op f (last v 0) = op g v := by
  rw [application,Ordinary.fold]
  exact min_eq_right hl

theorem even (v : Vec ℕ n) (y : ℕ) (hy : y ≠ 0) :
    let r := op h (last (last v y) (op f (last v y)))
    r ≤ op b (last v (2*y)) → op f (last v (2*y)) = r := by
  dsimp only
  rw [application,application,Ordinary.fold.eq_1 _ _ _ _ (2*y)]
  simp only [show 2*y ≠ 0 by omega,↓reduceIte,show 2*y/2=y by omega,show 2*y%2=0 by omega]
  exact min_eq_right

theorem odd (v : Vec ℕ n) (y : ℕ) :
    let r := op k (last (last v y) (op f (last v y)))
    r ≤ op b (last v (2*y+1)) → op f (last v (2*y+1)) = r := by
  dsimp only
  rw [application,application,Ordinary.fold.eq_1 _ _ _ _ (2*y+1)]
  simp only [show 2*y+1 ≠ 0 by omega,↓reduceIte,show (2*y+1)/2=y by omega,
    show (2*y+1)%2 ≠ 0 by omega]
  exact min_eq_right

end Standard

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
