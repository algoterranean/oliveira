module
public import FeasibleLowerBounds.FullClaim

/-! Finite one-sorted derivations whose conclusion explicitly requires a simple graph and an incorrect answer. The input context contains exactly nine arbitrary numeric parameters. -/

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

def translate (p : OpenFormula Inputs.Args) : T 9 := Recursion.lower (test (Erase.prop p))
def refuterClaim (q : ℕ) : T 9 := translate (Inputs.full q)
def refuterPower (ℓ N : ℕ) : T 9 := translate (Inputs.fullPower ℓ N)

namespace Presentation
variable (P : Presentation R)

noncomputable abbrev words : Ops :=
  letI := P.semiring
  letI := P.order
  letI := P.strict
  letI := P.canonical
  letI := P.difference
  letI := P.ordered
  P.model.interp.ops

theorem laws : Laws P.words := by
  let _ := P.semiring
  let _ := P.order
  let _ := P.strict
  let _ := P.canonical
  let _ := P.difference
  let _ := P.ordered
  exact P.model.interp.laws

noncomputable abbrev internal := Erase.model P.laws

theorem translate_iff (p : OpenFormula Inputs.Args) (ρ : Context P.internal Inputs.Args) :
    P.run (translate p) (Erase.pack P.words ρ) = P.s 0 ↔
      p.Realize P.internal.toLFPInterp ρ := by
  let _ := P.semiring
  let _ := P.order
  let _ := P.strict
  let _ := P.canonical
  let _ := P.difference
  let _ := P.ordered
  exact (P.model.interp.test_spec (Erase.prop p) _).trans (Erase.prop_spec P.laws ρ p)

theorem circuit_eq (q : ℕ) (ρ : Context P.internal Inputs.Args) :
    P.run (circuit q) (Erase.pack P.words ρ) =
      (Inputs.graph q).eval P.internal.toLFPInterp ρ := by
  let _ := P.semiring
  let _ := P.order
  let _ := P.strict
  let _ := P.canonical
  let _ := P.difference
  let _ := P.ordered
  exact (P.model.interp.value_spec (selector q) _).trans
    (Erase.str_spec P.laws ρ (Inputs.graph q))

end Presentation

namespace Calculus

theorem translate_proof {p : OpenFormula Inputs.Args} (h : Ground.Provable p) :
    Provable (translate p) := by
  apply complete
  intro S _ _ _ _ P v
  obtain ⟨ρ,rfl⟩ := Erase.strings P.words only_words v
  exact (P.translate_iff p ρ).mpr (Ground.sound P.internal ρ h)

theorem refuter_proof {q : ℕ} (hq : 2 ≤ q) : Provable (refuterClaim q) :=
  translate_proof (Inputs.full_proof hq)

theorem refuter_power_proof (ℓ : ℕ) : ∃ N : ℕ, Provable (refuterPower ℓ N) := by
  obtain ⟨N,h⟩ := Inputs.fullPower_proof ℓ
  exact ⟨N,translate_proof h⟩


variable (P : Presentation R) (w : P.internal.Num) (K : Board P.internal)
local notation "M" => P.internal
local notation "σ" => Inputs.supply M w K
local notation "v" => Erase.pack P.words σ

/-- Read back the conclusion on an arbitrary internal circuit.
Graph simplicity and disagreement refer to the same numeric output. -/
theorem refuter_iff (q : ℕ) :
    P.run (refuterClaim q) v = P.s 0 ↔
      ((M).le (Small.num M (Estimate.threshold q)) w → K.valid w →
        Estimate.small M w K.D.H q → K.error w (q+1) (P.run (circuit q) v)) := by
  rw [refuterClaim,P.translate_iff,Inputs.full_iff,Inputs.width_eq,Inputs.read_eq,P.circuit_eq]

theorem refuter_power_iff (ℓ N : ℕ) :
    P.run (refuterPower ℓ N) v = P.s 0 ↔
      ((M).le (Small.num M N) w → K.valid w → (M).le K.D.H (Descent.pow M w ℓ) →
        K.error w (max 2 ℓ+1) (P.run (circuit (max 2 ℓ)) v)) := by
  rw [refuterPower,P.translate_iff,Inputs.fullPower_iff,Inputs.width_eq,Inputs.read_eq,P.circuit_eq]

theorem explicit_error {q : ℕ} (hq : 2 ≤ q)
    (hw : (M).le (Small.num M (Estimate.threshold q)) w) (hv : K.valid w)
    (hs : Estimate.small M w K.D.H q) : K.error w (q+1) (P.run (circuit q) v) :=
  (refuter_iff P w K q).mp (sound (refuter_proof hq) P v) hw hv hs

/-- The same threshold supplies a finite derivation and the selector
guarantee simultaneously for all interpretations and all circuits. -/
theorem fixed_exponent (ℓ : ℕ) :
    ∃ N : ℕ, Provable (refuterPower ℓ N) ∧
      ∀ {S : Type} [Zero S] [Add S] [Mul S] [LE S] (A : Presentation S)
        (z : A.internal.Num) (J : Board A.internal),
        A.internal.le (Small.num A.internal N) z → J.valid z →
        A.internal.le J.D.H (Descent.pow A.internal z ℓ) →
        J.error z (max 2 ℓ+1) (A.run (circuit (max 2 ℓ))
          (Erase.pack A.words (Inputs.supply A.internal z J))) := by
  obtain ⟨N,hN⟩ := refuter_power_proof ℓ
  refine ⟨N,hN,?_⟩
  intro S _ _ _ _ A z J
  exact (refuter_power_iff A z J ℓ N).mp (sound hN A _)

end Calculus

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
