module
public import FeasibleLowerBounds.JerabekReduct
public import Mathlib.ModelTheory.Complexity

/-!
The correspondence on universal equations. Turn any finite paper derivation on nine inputs
into an entailment between Mathlib first-order sentences. Compactness bounds the axioms needed
for each fixed exponent.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

variable {M : Type} [L.Structure M]

def assertion (t : T 9) : L.Sentence := close (.eq (compile t) .one)

theorem universal_close {p : Y n} (hp : p.IsUniversal) : p.alls.IsUniversal := by
  induction n with
  | zero => exact hp
  | succ n ih => exact ih (.all hp)

theorem universal (t : T 9) : (assertion t).IsUniversal :=
  universal_close (p := (Pred.eq (compile t) .one).render free)
    (BoundedFormula.IsAtomic.equal _ _).isUniversal

theorem assertion_iff (M : Type) [L.Structure M] (t : T 9) :
    M ⊨ assertion t ↔ ∀ v : Vec M 9, run t v = succ 0 := by
  rw [assertion,close_iff]
  refine forall_congr' fun v => ?_
  rw [Pred.holds,Body.one,Body.at_succ,Body.at_zero]
  rfl

theorem fragment_consequence {t : T 9} (d : Calculus.Provable t) : Fragment ⊨ᵇ assertion t := by
  apply Theory.models_sentence_iff.mpr
  intro A
  exact (assertion_iff A t).mpr (Calculus.sound d (reduct A))

theorem consequence {t : T 9} (d : Calculus.Provable t) : PV₁ ⊨ᵇ assertion t := by
  apply Theory.models_sentence_iff.mpr
  intro A
  exact (assertion_iff A t).mpr (Calculus.sound d (reduct A))

theorem finite_consequence {t : T 9} (d : Calculus.Provable t) :
    ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ PV₁ ∧ (S : L.Theory) ⊨ᵇ assertion t :=
  Theory.models_iff_finset_models.mp (consequence d)

theorem explicit {q : ℕ} (hq : 2 ≤ q) : PV₁ ⊨ᵇ assertion (refuterClaim q) :=
  consequence (Calculus.refuter_proof hq)

theorem fixed_exponent (ℓ : ℕ) :
    ∃ N : ℕ, PV₁ ⊨ᵇ assertion (refuterPower ℓ N) := by
  obtain ⟨N,h⟩ := Calculus.refuter_power_proof ℓ
  exact ⟨N,consequence h⟩

theorem finite_exponent (ℓ : ℕ) :
    ∃ (N : ℕ) (S : Finset L.Sentence),
      (S : L.Theory) ⊆ PV₁ ∧ (S : L.Theory) ⊨ᵇ assertion (refuterPower ℓ N) := by
  obtain ⟨N,h⟩ := Calculus.refuter_power_proof ℓ
  exact ⟨N,finite_consequence h⟩

open Digits.Recursion (circuit)

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

section
variable (A : Type) [L.Structure A] [A ⊨ Fragment]
local notation "P" => reduct A
local notation "B" => Presentation.internal (reduct A)

/-- Equivalence on all input tuples, with no restriction to canonical
markers. Every tuple of nine numbers is a tuple of nine word arguments. -/
theorem translate_iff (p : OpenFormula Inputs.Args) :
    A ⊨ assertion (translate p) ↔
      ∀ ρ : Context B Inputs.Args, p.Realize (B).toLFPInterp ρ := by
  rw [assertion_iff]
  constructor
  · intro h ρ
    exact ((P).translate_iff p ρ).mp (h _)
  · intro h v
    obtain ⟨ρ,rfl⟩ := Erase.strings (P).words only_words v
    exact ((P).translate_iff p ρ).mpr (h ρ)

local notation "w" => Inputs.width.eval (VPVModel.toLFPInterp B)
local notation "J" => Inputs.desc.read B

theorem powers_iff (ℓ N : ℕ) :
    A ⊨ assertion (refuterPower ℓ N) ↔
      ∀ ρ : Context B Inputs.Args,
        (B).le (Small.num B N) (w ρ) → (J ρ).valid (w ρ) →
        (B).le (J ρ).D.H (Descent.pow B (w ρ) ℓ) →
        (J ρ).error (w ρ) (max 2 ℓ+1)
          (run (M := A) (circuit (max 2 ℓ)) (Erase.pack (P).words ρ)) := by
  rw [refuterPower,translate_iff]
  refine forall_congr' fun ρ => ?_
  rw [Inputs.fullPower_iff,← (P).circuit_eq]
  rfl

theorem explicit_iff (q : ℕ) :
    A ⊨ assertion (refuterClaim q) ↔
      ∀ ρ : Context B Inputs.Args,
        (B).le (Small.num B (Estimate.threshold q)) (w ρ) → (J ρ).valid (w ρ) →
        Estimate.small B (w ρ) (J ρ).D.H q →
        (J ρ).error (w ρ) (q+1)
          (run (M := A) (circuit q) (Erase.pack (P).words ρ)) := by
  rw [refuterClaim,translate_iff]
  refine forall_congr' fun ρ => ?_
  rw [Inputs.full_iff,← (P).circuit_eq]
  rfl

end

theorem readback (A : Type) [L.Structure A] [A ⊨ PV₁] (ℓ N : ℕ)
    (h : A ⊨ assertion (refuterPower ℓ N)) (z : (reduct A).internal.Num)
    (K : Board (reduct A).internal) :
    let P := reduct A
    let v := Erase.pack P.words (Inputs.supply P.internal z K)
    P.internal.le (Small.num P.internal N) z → K.valid z →
      P.internal.le K.D.H (Descent.pow P.internal z ℓ) →
      K.error z (max 2 ℓ+1) (run (M := A) (circuit (max 2 ℓ)) v) := by
  exact (Calculus.refuter_power_iff (reduct A) z K ℓ N).mp ((assertion_iff A _).mp h _)

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
