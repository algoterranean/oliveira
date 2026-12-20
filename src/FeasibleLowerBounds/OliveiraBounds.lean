module
public import FeasibleLowerBounds.OliveiraVerified

/-! The numerical lower-bound readings in arbitrary models. Each is equivalent to the indicated first-order sentence, including the converse implication. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

def Size43 (M : VPVModel.{0}) (d ℓ N : ℕ) :=
  ∀ η : Context M Ordered.Six,
    let E := M.toLFPInterp
    let n := Ordered.matrix.width.eval E η
    let g := Ordered.matrix.gates.eval E η
    let i := Ordered.output.eval E η
    M.le (Small.num M N) n → M.lt i (M.add (M.add n (Small.num M 2)) g) →
    Ordered.ordered M Ordered.matrix η → Ordered.depth M Ordered.matrix η d i →
    Cone.Computes M η 2 true → M.lt (Descent.pow M n ℓ) g

def Size44 (M : VPVModel.{0}) (ℓ k N : ℕ) :=
  ∀ n, M.le (Small.num M N) n → ∀ C : Wide.Circuit M,
    M.le C.endSlot (Wide.limit M n C.last) → C.valid n → Wide.Computes C n k →
      M.lt (Descent.pow M n ℓ) C.last

def SizeBinary (M : VPVModel.{0}) (ℓ k N : ℕ) :=
  ∀ n, M.le (Small.num M N) n → ∀ C : Board M,
    C.valid n → Binary.Computes M k n C → M.lt (Descent.pow M n ℓ) C.D.H

theorem Bound.models {φ : L.Sentence} (h : Bound φ) (A : Type) [L.Structure A] [A ⊨ Fragment] :
    A ⊨ φ := by
  obtain ⟨S,hs,hp⟩ := h.finite
  exact (FirstOrderProof.sound (hp.mono hs)).realize_sentence A

variable (A : Type) [L.Structure A] [A ⊨ Fragment]
local notation "B" => Presentation.internal (reduct A)

theorem size43_iff (d ℓ N : ℕ) :
    A ⊨ Cone.sentence d ℓ 2 true N ↔ Size43 B d ℓ N := by
  rw [Cone.iff_models]
  constructor
  · intro h η
    dsimp only
    intro hn hi ho hd hc
    exact Descent.notLe B fun hg => h η ⟨hn,hg,hi,ho,hd⟩ hc
  intro h _ η hv hc
  obtain ⟨hn,hg,hi,ho,hd⟩ := hv
  exact (ltLe B (h η hn hi ho hd hc) hg).2 rfl

theorem size44_iff (ℓ k N : ℕ) :
    A ⊨ Wide.sentence ℓ k N ↔ Size44 B ℓ k N := by
  rw [wide_iff]
  constructor
  · intro h n hn C hs hv hc
    exact Descent.notLe B fun hg => h n hn C ⟨hg,hs,hv⟩ hc
  intro h _ n hn C hd hc
  exact (ltLe B (h n hn C hd.2.1 hd.2.2 hc) hd.1).2 rfl

theorem sizeBinary_iff (ℓ k N : ℕ) :
    A ⊨ Binary.sentence ℓ k N ↔ SizeBinary B ℓ k N := by
  rw [binary_iff]
  constructor
  · intro h n hn C hv hc
    exact Descent.notLe B fun hg => h n hn C hv hg hc
  intro h _ n hn C hv hg hc
  exact (ltLe B (h n hn C hv hc) hg).2 rfl

end FeasibleLowerBounds.Internal.Oliveira
