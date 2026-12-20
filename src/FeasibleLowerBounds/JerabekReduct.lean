module
public import FeasibleLowerBounds.JerabekCompiler

/-!
Every model of the displayed first-order PV₁ theory yields a model of the paper calculus. The
map only interprets the symbols of the paper through the compiler. The carrier is unchanged.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

variable {M : Type} [L.Structure M]

section
variable (g : T n) (h k : T (n+2)) (b : T (n+1))
local notation "g′" => Symbol.name (compile g)
local notation "h′" => stepSymbol (compile h)
local notation "k′" => stepSymbol (compile k)
local notation "b′" => boundSymbol (compile b)
local notation "f" => Digits.Recursion.Term.limited g h k b
local notation "F" => Symbol.recursion g′ h′ k′ b′

theorem loop_call (x : M) (v : Vec M n) : run f (push x v) = op F (last v x) := by
  rw [run,compile,app_eval,back_eval,back_push]
  rfl

variable [M ⊨ Fragment]

theorem loop_bound (w : Vec M (n+1)) : run f w ≤ run b w := by
  have e : w = push (w 0) (fun i => w i.succ) := by
    funext i
    cases i using Fin.cases <;> simp [push]
  have hb := bounded g′ h′ k′ b′ (last (fun i => w i.succ) (w 0))
  rw [boundSymbol_eval] at hb
  rw [e,loop_call]
  exact hb

theorem loop_start (v : Vec M n) :
    run g v ≤ run b (push 0 v) → run f (push 0 v) = run g v := by
  have hb := start g′ h′ k′ b′ v
  rw [naming,boundSymbol_eval] at hb
  rw [loop_call]
  exact hb

theorem loop_even (y : M) (v : Vec M n) (hy : y ≠ 0) :
    let r := run h (push y (push (run f (push y v)) v))
    r ≤ run b (push (succ (succ 0)*y) v) → run f (push (succ (succ 0)*y) v) = r := by
  have he := even g′ h′ k′ b′ v y hy
  dsimp only at he ⊢
  rw [stepSymbol_eval,boundSymbol_eval] at he
  rw [loop_call,loop_call]
  exact he

theorem loop_odd (y : M) (v : Vec M n) :
    let r := run k (push y (push (run f (push y v)) v))
    r ≤ run b (push (succ (succ (succ 0)*y)) v) →
      run f (push (succ (succ (succ 0)*y)) v) = r := by
  have he := odd g′ h′ k′ b′ v y
  dsimp only at he ⊢
  rw [stepSymbol_eval,boundSymbol_eval] at he
  rw [loop_call,loop_call]
  exact he

end

def reduct (M : Type) [L.Structure M] [M ⊨ Fragment] : Presentation M where
  toElementary := elementary M
  len := length
  shr := shift
  smash := smash
  first := first
  digit := digit
  empty := empty M
  more := more
  unit := unit M
  double {x} hx := (smash_laws 0 x hx).1
  product y {x} hx := (smash_laws y x hx).2
  run := run
  arg _ _ := rfl
  zero v := Body.at_zero v
  one v := by rw [run,compile,Body.one,Body.at_succ,Body.at_zero]; rfl
  add a b v := Body.at_plus v (compile a) (compile b)
  mul a b v := Body.at_times v (compile a) (compile b)
  eval_len a v := Body.at_length v (compile a)
  eval_shr a b v := Body.at_shift v (compile a) (compile b)
  eval_smash a b v := Body.at_smash v (compile a) (compile b)
  comp := comp
  bound g h k b := loop_bound g h k b
  start g h k b := loop_start g h k b
  even g h k b := loop_even g h k b
  odd g h k b := loop_odd g h k b
  pind a b v E he hb hs := by
    rcases he with rfl|rfl
    · exact pind (.eq (compile a) (compile b)) v hb hs
    · exact pind (.le (compile a) (compile b)) v hb hs

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
