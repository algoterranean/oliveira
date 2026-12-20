module
public import FeasibleLowerBounds.ParitySpace
public import FeasibleLowerBounds.JerabekProof

/-! Universal arithmetic obligations for the two restriction scores. The number of repetitions is external. Both input lengths range over the model. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

open Word Word.Bootstrap Word.Digits

def compileTest (p : OpenFormula Γ) : Bootstrap.T Γ.length :=
  Recursion.lower (test (Erase.prop p))

theorem eval_test {R : Type} [Zero R] [Add R] [Mul R] [LE R] (P : Presentation R)
    (p : OpenFormula Γ) (ρ : Context P.internal Γ) :
    P.run (compileTest p) (Erase.pack P.words ρ) = P.s 0 ↔
      p.Realize P.internal.toLFPInterp ρ := by
  let _ := P.semiring
  let _ := P.order
  let _ := P.strict
  let _ := P.canonical
  let _ := P.difference
  let _ := P.ordered
  exact (P.model.interp.test_spec (Erase.prop p) _).trans (Erase.prop_spec P.laws ρ p)

open FirstOrder FirstOrder.Language
open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

def sentence (p : OpenFormula Γ) : L.Sentence :=
  close (.eq (compile (compileTest p)) .one)

theorem universal (p : OpenFormula Γ) : (sentence p).IsUniversal :=
  universal_close (p := (Pred.eq (compile (compileTest p)) .one).render free)
    (BoundedFormula.IsAtomic.equal _ _).isUniversal

theorem readback (A : Type) [L.Structure A] [A ⊨ Fragment] (p : OpenFormula Γ)
    (hΓ : ∀ s ∈ Γ, s = Sort2.str) :
    A ⊨ sentence p ↔ ∀ ρ : Context (reduct A).internal Γ,
      p.Realize (reduct A).internal.toLFPInterp ρ := by
  rw [sentence,close_iff]
  have eq (v : Vec A Γ.length) :
      (Pred.eq (compile (compileTest p)) .one).holds v ↔
      run (M := A) (compileTest p) v = Jerabek.succ 0 := by
    rw [Pred.holds,Body.one,Body.at_succ,Body.at_zero]
    rfl
  constructor
  · intro h ρ
    exact (eval_test (reduct A) p ρ).mp ((eq _).mp (h _))
  · intro h v
    obtain ⟨ρ,rfl⟩ := Erase.strings (reduct A).words hΓ v
    exact (eq _).mpr ((eval_test (reduct A) p ρ).mpr (h ρ))

theorem lift_proof {p : OpenFormula Γ} (hΓ : ∀ s ∈ Γ, s = Sort2.str)
    (d : Ground.Provable p) : Proves Fragment (sentence p) := by
  apply FirstOrderProof.complete
  apply Theory.models_sentence_iff.mpr
  intro A
  exact (readback A p hΓ).mpr (fun ρ => Ground.sound _ ρ d)

abbrev Args := [Sort2.str,Sort2.str]

def claim (d ℓ q j N : ℕ) : OpenFormula Args :=
  let X := LFPNumTerm.len (Γ := Args) (.svar .here)
  let Y := LFPNumTerm.len (Γ := Args) (.svar (.there .here))
  .imp (.leNum (literal N) X) (.imp (.leNum Y (powTerm X ℓ)) (spaceTest X Y d ℓ q j))

theorem claim_iff (d ℓ q j N : ℕ) (ρ : Context M Args) :
    (claim d ℓ q j N).Realize M.toLFPInterp ρ ↔
    (M.le (num M N) (M.len (ρ .here)) →
    M.le (M.len (ρ (.there .here))) (pow M (M.len (ρ .here)) ℓ) →
    Space M (M.len (ρ .here)) (M.len (ρ (.there .here))) (iter M (M.len (ρ .here)) j) d ℓ q) := by
  simp only [claim,OpenFormula.Realize,space_iff,powTerm_spec,literal_spec]
  rfl

theorem derivations (d ℓ q : ℕ) :
    ∃ N : ℕ, ∀ j ≤ d, Ground.Provable (claim d ℓ q j N) ∧
      Proves Fragment (sentence (claim d ℓ q j N)) ∧
      Proves PV₁ (sentence (claim d ℓ q j N)) := by
  obtain ⟨N,hN⟩ := uniform.{0} d ℓ q
  refine ⟨N,fun j hj => ?_⟩
  have hd : Ground.Provable (claim d ℓ q j N) := by
    apply Ground.complete
    intro M ρ
    exact (claim_iff M _ _ _ _ _ ρ).mpr fun hn hs => earlier M (hN M _ _ hn hs) hj
  have hp := lift_proof (by simp [Args]) hd
  exact ⟨hd,hp,hp.mono fragment_subset⟩

end FeasibleLowerBounds.Internal.Restriction
