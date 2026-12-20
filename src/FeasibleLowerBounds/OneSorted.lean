module
public import FeasibleLowerBounds.Failure

/-! Soundness of every axiom instance, including the auxiliary witnesses. A ground proof of a numeric equation is equivalent to satisfaction in all one-sorted models of the elementary presentation. -/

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

namespace Witness
noncomputable section
open Classical
variable (P : Presentation R) (ρ : Vec R 9)

theorem law {p : F} (h : Law p) : holds (v P ρ) p := by
  cases h with
  | refl x => exact rfl
  | symm x y => exact fun e => Eq.symm e
  | trans x y z => exact fun e g => Eq.trans e g
  | le x y u w =>
    simp only [holds,v]
    exact fun a b h => a ▸ b ▸ h
  | cs x y => exact congrArg P.s
  | cl x y => exact congrArg P.len
  | cadd x y u w => exact congrArg₂ (· + ·)
  | cmul x y u w => exact congrArg₂ (· * ·)
  | cshr x y u w => exact congrArg₂ P.shr
  | csmash x y u w => exact congrArg₂ P.smash
  | capp a w z => exact fun h => congrArg (P.run a) (same_eval P ρ w z h)
  | az x => exact P.az _
  | asucc x y => exact P.asucc _ _
  | mz x => exact P.mz _
  | msucc x y => exact P.msucc _ _
  | oz x => exact P.oz _
  | osucc x y =>
    simp only [holds,v,eval]
    exact ⟨(P.osucc _ _).mp,(P.osucc _ _).mpr⟩
  | first x => exact P.first _
  | digit x i => exact P.digit _ _
  | empty => exact P.empty
  | more x => exact P.more
  | unit => exact P.unit
  | double x => exact P.double
  | product x y => exact P.product _
  | arg i w => exact P.arg i (fun j => eval P ρ (w j))
  | zero w => exact P.zero _
  | one w => exact P.one _
  | add a b w => exact P.add a b _
  | mul a b w => exact P.mul a b _
  | shr a b w => exact P.eval_shr a b _
  | smash a b w => exact P.eval_smash a b _
  | len a w => exact P.eval_len a _
  | comp a σ w => exact P.comp a σ (fun i => eval P ρ (w i))
  | bound g h k t w => exact P.bound g h k t _
  | start g h k t w =>
    simp only [holds,v,eval,push_eval]
    exact P.start g h k t _
  | even g h k t y w =>
    simp only [holds,v,eval,push_eval]
    exact P.even g h k t _ _
  | odd g h k t y w =>
    simp only [holds,v,eval,push_eval]
    exact P.odd g h k t _ _
  | ind p x =>
    simp only [holds,subst_condition,eval]
    intro hz hs
    apply P.ind (formula P ρ p) hz
    exact all_of_counter (p := fun y => condition P ρ p y → condition P ρ p (P.s y)) hs
  | pind e a b w x =>
    simp only [holds,atom_eval,eval]
    intro hz hs
    let t := check P e a b (fun i => eval P ρ (w i))
    exact P.pind a b _ _ (rel_ok e) hz
      (all_of_counter (p := fun y => t (P.shr y (P.s 0)) → t y) hs) _

end
end Witness

theorem sound {t : T 9} (h : Provable t) (P : Presentation R) (ρ : Vec R 9) :
    P.run t ρ = P.s 0 :=
  h.sound (Witness.v P ρ) (fun _ hv => Witness.law P ρ hv)

theorem proof_iff (t : T 9) : Provable t ↔
    ∀ {S : Type} [Zero S] [Add S] [Mul S] [LE S] (P : Presentation S) (v : Vec S 9),
      P.run t v = P.s 0 :=
  ⟨fun h _ _ _ _ _ => sound h,complete t⟩

end Calculus

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
