module
public import FeasibleLowerBounds.JerabekStandard
public import FeasibleLowerBounds.FirstOrderComplete

/-!
Transfer to finite first-order derivability from the published axiom schemes. The conclusion
is an equation in the original language, without auxiliary witness constants.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

open FeasibleLowerBounds.FirstOrderProof (Proves)
open Digits.Recursion (circuit)

/-- This proof uses only open basic IND and atomic PIND. -/
theorem fragment_transfer {t : T 9} (d : Calculus.Provable t) : Proves Fragment (assertion t) :=
  FirstOrderProof.complete (fragment_consequence d)

theorem transfer {t : T 9} (d : Calculus.Provable t) : Proves PV₁ (assertion t) :=
  (fragment_transfer d).mono fragment_subset

theorem explicit_proof {q : ℕ} (hq : 2 ≤ q) : Proves PV₁ (assertion (refuterClaim q)) :=
  transfer (Calculus.refuter_proof hq)

theorem powers_proof (ℓ : ℕ) : ∃ N : ℕ, Proves PV₁ (assertion (refuterPower ℓ N)) := by
  obtain ⟨N,h⟩ := Calculus.refuter_power_proof ℓ
  exact ⟨N,transfer h⟩

/-- Obtain the axiom support from the derivation itself. -/
theorem fragment_finite (ℓ : ℕ) :
    ∃ (N : ℕ) (S : Finset L.Sentence),
      (S : L.Theory) ⊆ Fragment ∧ Proves (S : L.Theory) (assertion (refuterPower ℓ N)) := by
  obtain ⟨N,h⟩ := Calculus.refuter_power_proof ℓ
  exact ⟨N,(fragment_transfer h).support⟩

theorem finite_proof (ℓ : ℕ) :
    ∃ (N : ℕ) (S : Finset L.Sentence),
      (S : L.Theory) ⊆ PV₁ ∧ Proves (S : L.Theory) (assertion (refuterPower ℓ N)) := by
  obtain ⟨N,S,hs,h⟩ := fragment_finite ℓ
  exact ⟨N,S,Set.Subset.trans hs fragment_subset,h⟩

/-- The same N works in the finite derivation and in every model,
including when z or the circuit code is nonstandard. -/
theorem oliveira (ℓ : ℕ) :
    ∃ N : ℕ, Proves PV₁ (assertion (refuterPower ℓ N)) ∧
      ∀ (A : Type) [L.Structure A] [A ⊨ PV₁] (z : (reduct A).internal.Num)
        (K : Board (reduct A).internal),
        let P := reduct A
        let v := Erase.pack P.words (Inputs.supply P.internal z K)
        P.internal.le (Small.num P.internal N) z → K.valid z →
          P.internal.le K.D.H (Descent.pow P.internal z ℓ) →
          K.error z (max 2 ℓ+1) (run (M := A) (circuit (max 2 ℓ)) v) := by
  obtain ⟨N,h⟩ := powers_proof ℓ
  refine ⟨N,h,?_⟩
  intro A _ _ z K
  exact readback A ℓ N ((FirstOrderProof.sound h).realize_sentence A) z K

open Standard in
theorem consistent : ¬ Proves PV₁ (⊥ : L.Sentence) := by
  intro h
  exact (FirstOrderProof.sound h).realize_sentence ℕ

open Standard in
theorem zero_ne_one : ¬ Proves PV₁ (assertion .zero) := by
  intro h
  have hh := (assertion_iff ℕ _).mp ((FirstOrderProof.sound h).realize_sentence ℕ)
  exact Nat.zero_ne_one (hh (fun _ => 0))

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
