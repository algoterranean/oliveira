module
public import FeasibleLowerBounds.WeightedLoop

/-! §4.4 in arbitrary models. An internal weight increased by the right standard offset changes the MOD answer. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Flip

open Link
def divisible (n k : M.Num) (q : ℕ) :=
  Digit.rem M (M.add (M.add n M.one) M.one) (num M q) k = M.zero

def test (N : LFPNumTerm Γ) (X : LFPStrTerm Γ) (q : ℕ) : OpenFormula Γ :=
  .eqNum (Digit.remTerm (.add (.add N .one) .one) (literal q) (Count.term X N)) .zero

theorem test_iff (N : LFPNumTerm Γ) (X : LFPStrTerm Γ) (q : ℕ) (ρ : Context M Γ) :
    (test N X q).Realize M.toLFPInterp ρ ↔ divisible M (N.eval M.toLFPInterp ρ)
      (Count.total M (X.eval M.toLFPInterp ρ) (N.eval M.toLFPInterp ρ)) q := by
  simp only [test,OpenFormula.Realize,Digit.rem_spec,literal_spec,Count.term_spec,LFPNumTerm.eval]
  rfl

theorem change {n k : M.Num} {q : ℕ} (hq : 2 ≤ q) (hk : M.le k n) :
    ∃ j : ℕ, j < q ∧ (divisible M n (M.add k (num M j)) q ↔ ¬ divisible M n k q) := by
  let b := M.add n M.one
  let Q := num M q
  have hp := numPos M (show 1 ≤ q by omega)
  have hl := ltLe M ((M.b11 _ _).mp hk)
    (show M.le b (M.mul b Q) by rw [mulComm]; exact mulLower M hp b)
  obtain ⟨hi,hr,he⟩ := Digit.split M b Q k hl
  let i := Digit.div M b Q k
  let r := Digit.rem M b Q k
  have hi' : M.lt i (M.add b M.one) := (M.b11 _ _).mp hi.1
  have hc : M.add (M.mul i Q) r = k := he
  have e : Digit.rem M (M.add b M.one) Q k = r := by
    exact he ▸ (Digit.decode M _ _ hi' hr).2
  change ∃ j < q, Digit.rem M (M.add b M.one) Q (M.add k (num M j)) = M.zero ↔
    ¬ Digit.rem M (M.add b M.one) Q k = M.zero
  rw [e]
  by_cases hz : r = M.zero
  · have h1 : M.lt M.one Q := (succ_le M).mp
      (by rw [← Small.one M,← Small.add]; exact (Small.le_iff M).mpr hq)
    have ha : M.add k (num M 1) = coord M Q i M.one := by
      change M.add k (num M 1) = M.add (M.mul i Q) M.one
      rw [Small.one,← hc,hz,M.b3]
    refine ⟨1,by omega,?_⟩
    rw [ha,(Digit.decode M _ _ hi' h1).2,hz]
    simp [(Signal.zero_lt M).2.symm]
  obtain ⟨v,hv,he'⟩ := Small.below M hr.1
  change r = num M v at he'
  have hv' : 0 < v := Nat.pos_of_ne_zero fun h => hz (he'.trans (by rw [h]; rfl))
  have ha : M.add k (num M (q-v)) = coord M Q (M.add i M.one) M.zero := by
    change M.add k _ = M.add (M.mul (M.add i M.one) Q) M.zero
    rw [M.b3,← hc,addAssoc,he',← Small.add,Nat.add_sub_of_le hv,mulComm M (M.add i M.one),
      M.b6,mulComm M Q i]
  refine ⟨q-v,by omega,?_⟩
  have hg := (M.b11 _ _).mp ((succ_le M).mpr hi)
  rw [ha,(Digit.decode M _ _ hg (ltLe M (Signal.zero_lt M) hp)).2]
  simp [hz]

end Flip

end FeasibleLowerBounds.Internal.Restriction
