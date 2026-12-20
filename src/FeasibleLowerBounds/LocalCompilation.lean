module
public import FeasibleLowerBounds.WeightedLoop

/-! Proposition 7.1. Compile a fixed finite tree of records, branch tests, weighted scans and extraction terms. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

open Weighted

/-- Each record or selection extends the environment. A later branch can
use the completed records, with no access to later choices. -/
inductive Script : List Sort2 → Type
  | finish {Γ : List Sort2} (extract : LFPStrTerm Γ) : Script Γ
  | record {Γ : List Sort2} (x : LFPStrTerm Γ) (tail : Script (.str :: Γ)) : Script Γ
  | branch {Γ : List Sort2} (test : OpenFormula Γ) (yes no : Script Γ) : Script Γ
  | select {Γ : List Sort2} (stage : Plan Γ) (tail : Script (.str :: Γ)) : Script Γ

namespace Script
local notation "E" => M.toLFPInterp

def output : {Γ : List Sort2} → Script Γ → LFPStrTerm Γ
  | _, .finish x => x
  | _, .record x tail => (Sub.pushS x Data.same).strT tail.output
  | _, .branch test yes no => Branch.cond test yes.output no.output
  | _, .select p tail => (Sub.pushS p.output Data.same).strT tail.output

/-- The continuation of a selection has to work for *every* certified
outcome. It cannot silently assume that the selector finds a special one. -/
def Verified : {Γ : List Sort2} → Script Γ → Context M Γ → (M.Str → Prop) → Prop
  | _, .finish x, ρ, post => post (x.eval E ρ)
  | _, .record x tail, ρ, post => Verified tail (ScopedEnv.cons (x.eval E ρ) ρ) post
  | _, .branch test yes no, ρ, post =>
      (test.Realize E ρ → Verified yes ρ post) ∧ (¬test.Realize E ρ → Verified no ρ post)
  | _, .select p tail, ρ, post => p.input.Realize E ρ ∧ p.Verified M ρ ∧
      ∀ y, p.success.Realize E (ScopedEnv.cons y ρ) → Verified tail (ScopedEnv.cons y ρ) post

theorem run (s : Script Γ) (ρ : Context M Γ) (post : M.Str → Prop)
    (h : s.Verified M ρ post) : post (s.output.eval E ρ) := by
  induction s with
  | finish => exact h
  | record x tail ih =>
    rw [output,((Data.id_matches M ρ).pushS x).evalS]
    exact ih _ h
  | branch test yes no iy ino =>
    rw [output]
    by_cases ht : test.Realize E ρ
    · rw [Branch.cond_yes M _ ρ _ _ ht]
      exact iy ρ (h.1 ht)
    rw [Branch.cond_no M _ ρ _ _ ht]
    exact ino ρ (h.2 ht)
  | select p tail ih =>
    rw [output,((Data.id_matches M ρ).pushS p.output).evalS]
    exact ih _ (h.2.2 _ (p.run M ρ h.2.1))

def goal (s : Script Γ) (input : OpenFormula Γ) (success : OpenFormula (.str :: Γ)) :=
  OpenFormula.imp input ((Sub.pushS s.output Data.same).propT success)

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem derive (s : Script Γ) (input : OpenFormula Γ) (success : OpenFormula (.str :: Γ))
    (hΓ : ∀ t ∈ Γ, t = Sort2.str)
    (h : ∀ (M : VPVModel.{0}) (ρ : Context M Γ), input.Realize M.toLFPInterp ρ →
      s.Verified M ρ (fun y => success.Realize M.toLFPInterp (ScopedEnv.cons y ρ))) :
    Proves PV₁ (sentence (s.goal input success)) := by
  apply FirstOrderProof.Proves.mono _ fragment_subset
  apply lift_proof hΓ
  apply Ground.complete
  intro A η ha
  apply (((Data.id_matches A η).pushS s.output).realize success).mpr
  exact s.run A η _ (h A η ha)

end Script

end FeasibleLowerBounds.Internal.Restriction
