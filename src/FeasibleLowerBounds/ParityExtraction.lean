module
public import FeasibleLowerBounds.ParityProbes

/-! A universal PV₁ proof of the last step of the restriction argument, parameterized by the actual open circuit test. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Flip
def eqv (p q : OpenFormula Γ) := OpenFormula.and (.imp p q) (.imp q p)

theorem eqv_iff (p q : OpenFormula Γ) (ρ : Context M Γ) :
    (eqv p q).Realize M.toLFPInterp ρ ↔
      (p.Realize M.toLFPInterp ρ ↔ q.Realize M.toLFPInterp ρ) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

structure Task (Γ : List Sort2) where
  n : LFPNumTerm Γ
  active : LFPStrTerm Γ
  support : LFPStrTerm Γ
  preset : LFPStrTerm Γ
  circuit : OpenFormula (.str :: Γ)

namespace Task
variable (p : Task Γ) (q : ℕ) (invert : Bool)

def input (j : ℕ) := probeTerm p.n p.active p.support p.preset j

def eval (X : LFPStrTerm Γ) := (Sub.pushS X Weighted.Data.same).propT p.circuit

def target (X : LFPStrTerm Γ) :=
  if invert then OpenFormula.not (test p.n X q) else test p.n X q

def error (X : LFPStrTerm Γ) : OpenFormula Γ :=
  .and (.leNum (.len X) p.n) (.not (eqv (p.eval X) (p.target q invert X)))

def answer : ℕ → LFPStrTerm Γ
  | 0 => p.input 0
  | j+1 => Branch.cond (p.error q invert (p.input (j+1))) (p.input (j+1)) (answer j)

def same : ℕ → OpenFormula Γ
  | 0 => .eqNum .zero .zero
  | j+1 => .and (same j) (eqv (p.eval (p.input 0)) (p.eval (p.input (j+1))))

def room : OpenFormula Γ :=
  .leNum (.add (Count.term p.support p.n) (literal (q-1))) (Count.term p.active p.n)

def claim : OpenFormula Γ :=
  .imp (p.room q) (.imp (p.same (q-1)) (p.error q invert (p.answer q invert (q-1))))

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "n" => p.n.eval E ρ
local notation "A" => p.active.eval E ρ
local notation "S" => p.support.eval E ρ
local notation "X" => p.preset.eval E ρ
local notation "V" => probe M n A S X

theorem room_iff : (p.room q).Realize E ρ ↔
    M.le (M.add (Count.total M S n) (num M (q-1))) (Count.total M A n) := by
  simp only [room,OpenFormula.Realize,LFPNumTerm.eval,literal_spec,Count.term_spec]

theorem eval_iff (Z : LFPStrTerm Γ) :
    (p.eval Z).Realize E ρ ↔ p.circuit.Realize E (ScopedEnv.cons (Z.eval E ρ) ρ) :=
  ((Weighted.Data.id_matches M ρ).pushS Z).realize _

theorem target_iff (Z : LFPStrTerm Γ) : (p.target q invert Z).Realize E ρ ↔
    (if invert then ¬divisible M n (Count.total M (Z.eval E ρ) n) q
      else divisible M n (Count.total M (Z.eval E ρ) n) q) := by
  cases invert <;> simp [target,OpenFormula.Realize,test_iff]

theorem error_congr {Y Z : LFPStrTerm Γ} (he : Y.eval E ρ = Z.eval E ρ) :
    (p.error q invert Y).Realize E ρ ↔ (p.error q invert Z).Realize E ρ := by
  simp only [error,OpenFormula.Realize,LFPNumTerm.eval,eqv_iff,eval_iff,target_iff,he]

theorem constant {j k : ℕ} (h : (p.same k).Realize E ρ) (hj : j ≤ k) :
    (p.eval (p.input 0)).Realize E ρ ↔ (p.eval (p.input j)).Realize E ρ := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; rfl
  | succ k ih =>
    by_cases he : j = k+1
    · subst j; exact (eqv_iff M _ _ ρ).mp h.2
    exact ih h.1 (by omega)

theorem selects {j k : ℕ} (hj : j ≤ k) (h : (p.error q invert (p.input j)).Realize E ρ) :
    (p.error q invert (p.answer q invert k)).Realize E ρ := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; exact h
  | succ k ih =>
    rw [answer]
    by_cases he : (p.error q invert (p.input (k+1))).Realize E ρ
    · exact (error_congr M p q invert ρ (Branch.cond_yes M _ ρ _ _ he)).mpr he
    have hn : j ≠ k+1 := by rintro rfl; contradiction
    exact (error_congr M p q invert ρ (Branch.cond_no M _ ρ _ _ he)).mpr (ih (by omega))

theorem width (hr : (p.room q).Realize E ρ) {j : ℕ} (hj : j < q) :
    Good M n A S X j :=
  probes M n A S X j (M.le_trans (addMono M (reflN M _)
    ((Small.le_iff M).mpr (show j ≤ q-1 by omega))) ((room_iff M p q ρ).mp hr))

theorem extraction (hq : 2 ≤ q) : (p.claim q invert).Realize E ρ := by
  intro hr hc
  have h0 := width M p q ρ hr (show 0 < q by omega)
  obtain ⟨j,hj,he⟩ := Flip.change M hq (Count.bounded M (V 0) n)
  have h := width M p q ρ hr hj
  have e := constant M p ρ hc (show j ≤ q-1 by omega)
  have ht : (p.target q invert (p.input j)).Realize E ρ ↔
      ¬(p.target q invert (p.input 0)).Realize E ρ := by
    rw [target_iff,target_iff]
    simp only [input,probe_eval,h.count,he]
    cases invert <;> simp
  by_cases hm : (p.eval (p.input 0)).Realize E ρ ↔ (p.target q invert (p.input 0)).Realize E ρ
  · apply selects M p q invert ρ (show j ≤ q-1 by omega)
    refine ⟨?_,?_⟩
    · simp only [OpenFormula.Realize,LFPNumTerm.eval,input,probe_eval]; exact h.width
    · intro hx
      have hn := (hm.symm.trans e).trans (((eqv_iff M _ _ _).mp hx).trans ht)
      exact (iff_not_self hn)
  · apply selects M p q invert ρ (Nat.zero_le (q-1))
    refine ⟨?_,fun h => hm ((eqv_iff M _ _ _).mp h)⟩
    simp only [OpenFormula.Realize,LFPNumTerm.eval,input,probe_eval]; exact h0.width

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem proof (hq : 2 ≤ q) (hΓ : ∀ t ∈ Γ, t = Sort2.str) :
    Proves PV₁ (sentence (p.claim q invert)) :=
  (lift_proof hΓ (Ground.complete (fun M ρ => extraction M p q invert ρ hq))).mono
    fragment_subset

end Task
end Flip

end FeasibleLowerBounds.Internal.Restriction
