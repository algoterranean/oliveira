module
public import FeasibleLowerBounds.Subtract

/-! Compile away numerical comparison and subtraction. All inputs, as well as the recursive arguments, live in a single possibly nonstandard carrier. -/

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
variable {B : Base R} (J : Model B)

def lower : {n : ℕ} → Code n → Term n
  | _, .arg i => .arg i
  | _, .zero => .zero
  | _, .one => .one
  | _, .add a b => .add (lower a) (lower b)
  | _, .mul a b => .mul (lower a) (lower b)
  | _, .sub a b => .sub (lower a) (lower b)
  | _, .len a => .len (lower a)
  | _, .shr a b => .shr (lower a) (lower b)
  | _, .smash a b => .smash (lower a) (lower b)
  | _, .branch a b c d => .branch (lower a) (lower b) (lower c) (lower d)
  | _, .comp a σ => .comp (lower a) (fun i => lower (σ i))
  | _, .limited g h t => .limited (lower g) (lower h) (lower h) (lower t)

namespace Model

def interp : Interpretation B where
  run a := J.run (lower a)
  arg := J.arg
  zero := J.zero
  one := J.one
  add a b := J.add (lower a) (lower b)
  mul a b := J.mul (lower a) (lower b)
  sub a b := J.sub (lower a) (lower b)
  len a := J.len (lower a)
  shr a b := J.shr (lower a) (lower b)
  smash a b := J.smash (lower a) (lower b)
  branch a b c d := J.branch (lower a) (lower b) (lower c) (lower d)
  comp a σ := J.comp (lower a) (fun i => lower (σ i))
  bound g h t := J.bound (lower g) (lower h) (lower h) (lower t)
  start g h t := J.start (lower g) (lower h) (lower h) (lower t)
  step g h t := J.step (lower g) (lower h) (lower t)
  pind p v h0 hs := by
    apply J.atom (p := fun x => J.run (lower p) (push x v) = 1) (lower p) .one v Eq (.inl rfl)
    · intro x
      rw [J.one]
    · exact h0
    · exact hs

end Model

def circuit (q : ℕ) : Term 9 := lower (value (selector q))
def statement (q : ℕ) : Term 9 := lower (test (claim q))
def polynomial (ℓ N : ℕ) : Term 9 := lower (test (fixed ℓ N))

theorem main {q : ℕ} (hq : 2 ≤ q) (v : Vec R 9) : J.run (statement q) v = 1 :=
  J.interp.main hq v

theorem powers (ℓ : ℕ) :
    ∃ N : ℕ, ∀ {S : Type} [CommSemiring S] [LinearOrder S] [IsStrictOrderedRing S]
      [CanonicallyOrderedAdd S] [_root_.Sub S] [OrderedSub S]
      {D : Base S} (A : Model D) (v : Vec S 9), A.run (polynomial ℓ N) v = 1 := by
  obtain ⟨N,h⟩ := Interpretation.powers ℓ
  refine ⟨N,?_⟩
  intro S _ _ _ _ _ _ D A v
  exact h A.interp v

theorem error (w : (Erase.model J.interp.laws).Num) (K : Board (Erase.model J.interp.laws))
    {q : ℕ} (hq : 2 ≤ q)
    (hw : (Erase.model J.interp.laws).le
      (Small.num (Erase.model J.interp.laws) (Estimate.threshold q)) w)
    (hv : K.valid w) (hs : Estimate.small (Erase.model J.interp.laws) w K.D.H q) :
    K.error w (q+1) (J.run (circuit q)
      (Erase.pack J.interp.ops (Inputs.supply (Erase.model J.interp.laws) w K))) :=
  J.interp.error w K hq hw hv hs

end Recursion

end Digits

end Word

end Internal
end FeasibleLowerBounds
