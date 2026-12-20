module
public import FeasibleLowerBounds.QuotientInduction

/-! Turn any assignment satisfying the listed instances into a model of the one-sorted presentation. Propositional compactness produces finite derivations of equations on the nine inputs. -/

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

namespace Calculus

namespace Diagram
noncomputable section
open Tree

variable (A : Diagram)

theorem arg_val (v : Vec A.Carrier n) (i : Fin n) : A.q (A.reps v i) = v i := A.out _
theorem comp_val (v : Vec Tree n) (σ : Fin m → T n) :
    A.env (fun i => Tree.app (σ i) v) = fun i => A.run (σ i) (A.env v) :=
  funext fun i => A.app (σ i) v

macro "instance_law " a:ident " from " h:term : tactic => `(tactic|
  simpa only [holds,($a).eq,($a).le,($a).succ,($a).zero,($a).add,($a).mul,($a).len,($a).shr,($a).smash,
    ($a).app,($a).push_env,($a).env_reps,($a).comp_val,($a).arg_val,($a).out] using ($a).law $h)

def structureOf : Presentation A.Carrier where
  s := A.s
  len := A.size
  shr := A.shift
  smash := A.power
  run := A.run
  ind := A.induction
  pind := A.pind
  az x := by
    instance_law A from (.az x.out)
  asucc x y := by
    instance_law A from (.asucc x.out y.out)
  mz x := by
    instance_law A from (.mz x.out)
  msucc x y := by
    instance_law A from (.msucc x.out y.out)
  oz x := by
    instance_law A from (.oz x.out)
  osucc x y := by
    apply (fun h : (_ → _) ∧ (_ → _) => Iff.intro h.1 h.2)
    instance_law A from (.osucc x.out y.out)
  first x := by
    instance_law A from (.first x.out)
  digit x y := by
    instance_law A from (.digit x.out y.out)
  empty  := by
    instance_law A from (.empty)
  more {x} := by
    instance_law A from (.more x.out)
  unit  := by
    instance_law A from (.unit)
  double {x} := by
    instance_law A from (.double x.out)
  product x {y} := by
    instance_law A from (.product x.out y.out)
  arg i v := by
    instance_law A from (.arg i (A.reps v))
  zero v := by
    instance_law A from (.zero (A.reps v))
  one v := by
    instance_law A from (.one (A.reps v))
  add a b v := by
    instance_law A from (.add a b (A.reps v))
  mul a b v := by
    instance_law A from (.mul a b (A.reps v))
  eval_len a v := by
    instance_law A from (.len a (A.reps v))
  eval_shr a b v := by
    instance_law A from (.shr a b (A.reps v))
  eval_smash a b v := by
    instance_law A from (.smash a b (A.reps v))
  comp a σ v := by
    instance_law A from (.comp a σ (A.reps v))
  bound g h k t v := by
    instance_law A from (.bound g h k t (A.reps v))
  start g h k t v := by
    instance_law A from (.start g h k t (A.reps v))
  even g h k t y v := by
    instance_law A from (.even g h k t y.out (A.reps v))
  odd g h k t y v := by
    instance_law A from (.odd g h k t y.out (A.reps v))

end
end Diagram

theorem complete (t : T 9)
    (h : ∀ {S : Type} [Zero S] [Add S] [Mul S] [LE S] (P : Presentation S) (v : Vec S 9),
      P.run t v = P.s 0) : Provable t := by
  apply compact
  intro v hv
  let A : Diagram := ⟨v,fun {_} h => hv _ h⟩
  apply (A.eq _ _).mpr
  rw [A.app,A.succ,A.zero]
  exact h A.structureOf (A.env Tree.input)

theorem main_proof {q : ℕ} (hq : 2 ≤ q) : Provable (statement q) := by
  apply complete
  intro S _ _ _ _ P v
  exact P.main hq v

theorem powers_proof (ℓ : ℕ) : ∃ N : ℕ, Provable (polynomial ℓ N) := by
  obtain ⟨N,h⟩ := Presentation.powers ℓ
  exact ⟨N,complete _ h⟩

end Calculus

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
