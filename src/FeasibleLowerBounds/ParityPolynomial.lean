module
public import FeasibleLowerBounds.ParityRoot

/-! A fixed polynomial can be compiled to a term and bounded by its coefficient sum times a power in any model. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

inductive Poly
  | c (k : ℕ)
  | X
  | add (p q : Poly)
  | mul (p q : Poly)
  | power (p : Poly) (k : ℕ)

namespace Poly

def deg : Poly → ℕ
  | .c _ => 0
  | .X => 1
  | .add p q => max p.deg q.deg
  | .mul p q => p.deg + q.deg
  | .power p k => p.deg*k

def coeff : Poly → ℕ
  | .c k => k
  | .X => 1
  | .add p q => p.coeff + q.coeff
  | .mul p q => p.coeff * q.coeff
  | .power p k => p.coeff^k

def term (W : LFPNumTerm Γ) : Poly → LFPNumTerm Γ
  | .c k => literal k
  | .X => W
  | .add p q => .add (term W p) (term W q)
  | .mul p q => .mul (term W p) (term W q)
  | .power p k => powTerm (term W p) k

def val (x : M.Num) : Poly → M.Num
  | .c k => num M k
  | .X => x
  | .add p q => M.add (val x p) (val x q)
  | .mul p q => M.mul (val x p) (val x q)
  | .power p k => pow M (val x p) k

theorem term_eval (W : LFPNumTerm Γ) (p : Poly) (ρ : Context M Γ) :
    (p.term W).eval M.toLFPInterp ρ = p.val M (W.eval M.toLFPInterp ρ) := by
  induction p <;> simp only [term,val,literal_spec,powTerm_spec,LFPNumTerm.eval, *]

theorem bound {x : M.Num} (h : M.le M.one x) (p : Poly) :
    M.le (p.val M x) (M.mul (num M p.coeff) (pow M x p.deg)) := by
  induction p with
  | c k => rw [deg,coeff,val,pow,mulOne]; exact reflN _ _
  | X => rw [val,coeff,deg,powOne,Small.one,oneMul]; exact reflN _ _
  | add p q ih ik =>
    rw [val,coeff,deg,Small.add,mulComm,mulAdd]
    apply addMono
    · exact M.le_trans ih (by rw [mulComm]; exact mulMonoR M (pow_mono M h (le_max_left _ _)) _)
    · exact M.le_trans ik (by rw [mulComm]; exact mulMonoR M (pow_mono M h (le_max_right _ _)) _)
  | mul p q ih ik =>
    rw [val,coeff,deg,Small.mul,pow_add,mulShuffle]
    exact mulMonoBoth M ih ik
  | power p k ih =>
    rw [val,coeff,deg,numPower,← powPow,← powMul]
    exact powMono M ih _

theorem small (p : Poly) :
    ∃ N : ℕ, ∀ (M : VPVModel.{u}) (n : M.Num), M.le (num M N) n →
      M.lt (p.val M (Binary.digits M n)) n := by
  obtain ⟨t,ht,hc⟩ := start_exponent p.coeff p.deg
  refine ⟨2^t,fun M n hn => ?_⟩
  have hp := M.le_trans (numPos M (show 1 ≤ 2^t from Nat.pow_pos (by omega))) hn
  exact leLt M (bound M (Binary.positive M n hp) p) (Binary.saving M n ht hc hn)

end Poly

def supportPoly (r ℓ : ℕ) : Poly :=
  let u := Poly.mul (.c (exponent ℓ+1)) .X
  let P := Poly.add (.add (.mul (.c (2^r)) u) (.c r)) (.c 1)
  let A := Poly.mul (.c (2*r)) P
  .add (.mul (.mul (.c (r+1)) (.power A r)) (.c r)) (.mul P (.c r))

def volumePoly (r ℓ : ℕ) : Poly :=
  let s := Poly.power .X ℓ
  .add (.mul s (.mul (.add (.add .X (.c 2)) s) (.c (2^r)))) s

theorem volume_deg (r ℓ : ℕ) : (volumePoly r ℓ).deg + 1 ≤ exponent ℓ := by
  simp only [volumePoly,Poly.deg,one_mul,exponent]
  omega

end FeasibleLowerBounds.Internal.Restriction
