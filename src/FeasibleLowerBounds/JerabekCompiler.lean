module
public import FeasibleLowerBounds.JerabekRules

/-!
Compiler from the paper's one-sorted language to named terms. Move the recursive argument to
the end of the parameter tuple and undo this permutation in the bound and step symbols.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

variable {M : Type} [L.Structure M]

def back (v : Vec α (n+1)) : Vec α (n+1) := last (fun i => v i.succ) (v 0)
def front (v : Vec α (n+1)) : Vec α (n+1) := push (v (Fin.last n)) (Fin.init v)
def stepArgs (v : Vec α (n+2)) : Vec α (n+2) :=
  push (Fin.init v (Fin.last n)) (push (v (Fin.last (n+1))) (Fin.init (Fin.init v)))

theorem back_push (v : Vec α n) (x : α) : back (push x v) = last v x := by
  simp [back,push]

theorem front_last (v : Vec α n) (x : α) : front (last v x) = push x v := by
  simp [front,last]

theorem stepArgs_last (v : Vec α n) (x z : α) :
    stepArgs (last (last v x) z) = push x (push z v) := by
  simp [stepArgs,last]

theorem front_eval (v : Vec M (n+1)) :
    (fun i => (front vars i).eval v) = front v := by
  unfold front push
  rw [map_push]
  rfl

theorem step_eval (v : Vec M (n+2)) :
    (fun i => (stepArgs vars i).eval v) = stepArgs v := by
  unfold stepArgs push
  rw [map_push,map_push]
  rfl

theorem back_eval (v : Vec M (n+1)) :
    (fun i => (back vars i).eval v) = back v := by
  unfold back
  rw [eval_last]
  rfl

def stepSymbol (h : Body (n+2)) := Symbol.name (h.sub (stepArgs vars))
def boundSymbol (b : Body (n+1)) := Symbol.name (b.sub (front vars))
def loopSymbol (g : Body n) (h k : Body (n+2)) (b : Body (n+1)) : Symbol (n+1) :=
  .recursion (.name g) (stepSymbol h) (stepSymbol k) (boundSymbol b)

def compile : {n : ℕ} → T n → Body n
  | _, .arg i => .var i
  | _, .zero => .zero
  | _, .one => .one
  | _, .add x y => .plus (compile x) (compile y)
  | _, .mul x y => .times (compile x) (compile y)
  | _, .len x => .length (compile x)
  | _, .shr x y => .shift (compile x) (compile y)
  | _, .smash x y => .smash (compile x) (compile y)
  | _, .comp a σ => .app (.name (compile a)) (fun i => compile (σ i))
  | _, .limited g h k b =>
    .app (loopSymbol (compile g) (compile h) (compile k) (compile b)) (back vars)

def run (t : T n) (v : Vec M n) := (compile t).eval v

variable [M ⊨ Fragment]

theorem stepSymbol_eval (h : Body (n+2)) (v : Vec M n) (x z : M) :
    op (stepSymbol h) (last (last v x) z) = h.eval (push x (push z v)) := by
  rw [stepSymbol,naming,Body.sub_eval,step_eval,stepArgs_last]

theorem boundSymbol_eval (b : Body (n+1)) (v : Vec M n) (x : M) :
    op (boundSymbol b) (last v x) = b.eval (push x v) := by
  rw [boundSymbol,naming,Body.sub_eval,front_eval,front_last]

theorem comp (a : T m) (σ : Fin m → T n) (v : Vec M n) :
    run (.comp a σ) v = run a (fun i => run (σ i) v) := by
  rw [run,compile,app_eval,naming]
  rfl

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
