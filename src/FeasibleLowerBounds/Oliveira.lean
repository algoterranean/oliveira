module
public import FeasibleLowerBounds.OliveiraBounds

/-! Oliveira 4.3 and 4.4. Each statement pairs a finite derivation with the numerical lower bound in every model of the fragment and the corresponding result for ordinary circuits. The threshold is common to all three clauses. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

/-- Only the designated output has a depth bound. NOT gates are free for depth,
and the size bound counts all internal gates, including unused ones. -/
theorem theorem43 (d ℓ : ℕ) :
    ∃ N ≥ 1, Bound (Cone.sentence d ℓ 2 true N) ∧
      (∀ (A : Type) [L.Structure A] [A ⊨ Fragment], Size43 (reduct A).internal d ℓ N) ∧
      ∀ n ≥ N, ∀ C : Parity.DAG, C.Ordered n → C.Depth n d C.output →
        (∀ l : List Bool, l.length = n →
          C.eval n (Parity.DAG.read l) = decide (Parity.DAG.weight n (Parity.DAG.read l) % 2 = 1)) →
        n^ℓ < C.gates.length := by
  obtain ⟨N,hN,h,he⟩ := Ordinary.outputVerified d ℓ
  refine ⟨N,hN,h,fun A _ _ => (size43_iff A d ℓ N).mp (h.models A),?_⟩
  intro n hn C hc hd good
  by_contra! hs
  obtain ⟨l,hl,e⟩ := he n hn C hc hs hd
  exact e (good l hl)

/-- Arbitrary finite fan-in AND and OR. The input variables are edges.
The exponent includes the cost of expanding each gate into a binary fold. -/
theorem theorem44 (ℓ : ℕ) :
    let k := ℓ + max 2 ℓ + 2
    ∃ N, Bound (Wide.sentence ℓ k N) ∧
      (∀ (A : Type) [L.Structure A] [A ⊨ Fragment], Size44 (reduct A).internal ℓ k N) ∧
      ∀ n ≥ N, ∀ s, ∀ C : Ordinary.DAG n s,
        (∀ g, Ordinary.Simple n g → (C.Accepts g ↔ FeasibleLowerBounds.Clique n k g)) → n^ℓ < s := by
  obtain ⟨N,h⟩ := Wide.proof ℓ
  refine ⟨N,h,fun A _ _ => (size44_iff A ℓ _ N).mp (h.models A),?_⟩
  intro n hn s C good
  by_contra! hs
  obtain ⟨g,hg,e⟩ := C.counterexample h hn hs
  exact e (good g hg)

/-- The sharper parameter for the original binary monotone DAG type. -/
theorem theorem44_binary (ℓ : ℕ) :
    let k := max 2 ℓ + 1
    ∃ N, Bound (Binary.sentence ℓ k N) ∧
      (∀ (A : Type) [L.Structure A] [A ⊨ Fragment], SizeBinary (reduct A).internal ℓ k N) ∧
      ∀ n ≥ N, ∀ s, ∀ C : FeasibleLowerBounds.Circuit n s,
        (∀ g, Ordinary.Simple n g → (C.value g ↔ FeasibleLowerBounds.Clique n k g)) → n^ℓ < s := by
  obtain ⟨N,h,he⟩ := Ordinary.binaryVerified ℓ
  refine ⟨N,h,fun A _ _ => (sizeBinary_iff A ℓ _ N).mp (h.models A),?_⟩
  intro n hn s C good
  by_contra! hs
  obtain ⟨g,hg,e⟩ := he n hn s hs C
  exact e (good g hg)

end FeasibleLowerBounds.Internal.Oliveira
