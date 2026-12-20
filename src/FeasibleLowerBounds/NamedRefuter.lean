module
public import FeasibleLowerBounds.NamedSymbol

/-! A universal implication between tests with explicit refuter and trace symbols. The finite axiom support, machine theorem and model guarantee share one threshold. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction.Named
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.TermTime.Raw (term premise)
open Word Word.Bootstrap Word.Digits
open FirstOrder FirstOrder.Language
open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

open FeasibleLowerBounds.TermTime.Bridge (Verified verify)
variable {d ℓ a b N : ℕ} {invert : Bool}

theorem fragment (h : Verified d ℓ a invert N b) :
    Proves Fragment (claim d ℓ a invert N) := by
  have hp := lift_proof (Γ := Ordered.Six) (by simp [Ordered.Six]) (Ground.complete h.models)
  apply FirstOrderProof.complete
  apply Theory.models_sentence_iff.mpr
  intro A
  exact (equivalent d ℓ a invert N A).mpr ((FirstOrderProof.sound hp).realize_sentence A)

/-- All interpretations of the symbol in a model of the fragment are required to
agree with the specified bit bound, trace equations and designated output test. -/
def Refutes (d ℓ a : ℕ) (invert : Bool) (N : ℕ) :=
  ∀ (A : Type) [L.Structure A] [A ⊨ Fragment] (η : Context (reduct A).internal Ordered.Six),
    let B := (reduct A).internal
    let x := op (M := A) (refuter d ℓ a invert) (inputs A η)
    let y := op (M := A) (log d ℓ a invert) (inputs A η)
    let w := Ordered.matrix.width.eval B.toLFPInterp η
    let i := Ordered.output.eval B.toLFPInterp η
    let mod := Flip.divisible B w (Count.total B x w) a
    (premise d ℓ N).Realize B.toLFPInterp η →
      B.le (B.len x) w ∧ Ordered.evaluates B Ordered.matrix η x y ∧
        ¬(B.bit y i ↔ if invert then ¬mod else mod)

theorem readback (h : Proves Fragment (claim d ℓ a invert N)) : Refutes d ℓ a invert N := by
  intro A _ _ η
  have hp := (FirstOrderProof.sound h).realize_sentence A
  rw [claim,close_iff] at hp
  have he := hp (inputs A η)
  rw [Pred.holds,test_iff,passes_iff] at he
  erw [check_iff] at he
  exact he

structure Result (d ℓ a : ℕ) (invert : Bool) (N b : ℕ) : Prop where
  binary : Verified d ℓ a invert N b
  universal : (claim d ℓ a invert N).IsUniversal
  proof : Proves PV₁ (claim d ℓ a invert N)
  finite : ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ Fragment ∧
    Proves (S : L.Theory) (claim d ℓ a invert N)
  refutes : Refutes d ℓ a invert N

theorem result (d ℓ a : ℕ) (invert : Bool) (ha : 2 ≤ a) :
    ∃ N b : ℕ, Result d ℓ a invert N b := by
  obtain ⟨N,b,h⟩ := verify d ℓ a invert ha
  have hp := fragment h
  exact ⟨N,b,h,isUniversal ..,hp.mono fragment_subset,hp.support,readback hp⟩

theorem parity (d ℓ : ℕ) : ∃ N b : ℕ, Result d ℓ 2 true N b :=
  result d ℓ 2 true (by decide)

theorem modular (d ℓ a : ℕ) (ha : 2 ≤ a) : ∃ N b : ℕ, Result d ℓ a false N b :=
  result d ℓ a false ha

end FeasibleLowerBounds.Internal.Restriction.Named
