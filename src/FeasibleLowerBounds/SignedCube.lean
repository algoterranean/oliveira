module
public import FeasibleLowerBounds.SignedThreshold

/-! A truth-table row as a consistent signed term. Its width is bounded by the child support and satisfaction means agreement there. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Cube
open Project Incidence Link Count
variable (w : M.Num) (S Z : M.Str)
local notation "L" => lanes M w

def make := inter M L (CleanSigned.pull M w S) (Fill.truth M w Z)

def term (W : LFPNumTerm Γ) (A X : LFPStrTerm Γ) :=
  Count.combine true (laneTerm W) (CleanSigned.pullTerm W A) (Fill.literals W X)

theorem term_spec (W : LFPNumTerm Γ) (A X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term W A X).eval M.toLFPInterp ρ =
      make M (W.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) := by
  rw [term,Count.combine_spec,Fill.literals_spec]
  simp only [CleanSigned.pullTerm,LFPStrTerm.eval,TermEnv.eval,laneTerm,LFPNumTerm.eval,literal_spec]
  rfl

theorem member (a : M.Num) :
    M.bit (make M w S Z) a ↔ M.lt a L ∧ M.bit S (varOf M L a) ∧
      (M.bit Z (varOf M L a) ↔ sign M w a = M.one) := by
  rw [make,and_iff,CleanSigned.pull_iff,Fill.truth_iff]
  tauto

theorem decode {a : M.Num} (ha : M.lt a L) :
    coord M (num M 2) (varOf M L a) (sign M w a) = a := by
  have e := ltLe M ha (show M.le L (M.mul L (num M 2)) by
    rw [mulComm]; exact mulLower M (numPos M (by decide)) _)
  exact (Digit.split M L _ _ e).2.2

theorem binary {b : M.Num} (hb : M.lt b (num M 2)) : b = M.zero ∨ b = M.one := by
  obtain ⟨i,hi,e⟩ := below M hb.1
  have hn := hb.2
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact .inl e
  · exact .inr (e.trans (Small.one M))
  exact (hn e).elim

theorem coherent : consistent M w (make M w S Z) := by
  intro a ha hx b hb hy he
  have ea := ((member ..).mp hx).2.2
  have eb := ((member ..).mp hy).2.2
  rw [he] at ea
  have hs : sign M w a = sign M w b := by
    by_cases h : M.bit Z (varOf M L b)
    · exact (ea.mp h).trans (eb.mp h).symm
    exact ((binary M (Project.range M w ha).2).resolve_right (mt ea.mpr h)).trans
      ((binary M (Project.range M w hb).2).resolve_right (mt eb.mpr h)).symm
  exact (decode M w ha).symm.trans (by rw [he,hs,decode M w hb])

theorem small : M.le (total M (make M w S Z) L) (total M S w) := by
  have h := Mask.coverCols M (Project.graph M w) S (make M w S Z) L w M.one
    (by
      intro i hi _
      apply singleton M
      intro a ha h b hb h'
      obtain ⟨_,hx,he⟩ := (Mask.row_iff M _ _ _ _ _ hi ha).mp h
      obtain ⟨_,hy,hf⟩ := (Mask.row_iff M _ _ _ _ _ hi hb).mp h'
      exact coherent M w S Z a ha hx b hb hy
        (((graph_iff M w hi ha).mp he).trans ((graph_iff M w hi hb).mp hf).symm))
    (by
      intro a ha hx
      have hi := (Project.range M w ha).1
      exact ⟨_,hi,((member ..).mp hx).2.1,(graph_iff M w hi ha).mpr rfl⟩)
  rw [mulComm,mulOne] at h
  exact h

def same (X : M.Str) := ∀ i, M.lt i w → M.bit S i → (M.bit Z i ↔ M.bit X i)

theorem holds (X : M.Str) :
    SignedReduce.Value.holds M L (Fill.truth M w X) (make M w S Z) ↔ same M w S Z X := by
  constructor
  · intro h i hi hs
    let b := Polarity.want M Z i
    have hb := Polarity.want_lt M Z i
    have ha := Raw.address M hi hb
    have hi' : M.lt i L := ltLe M hi (by rw [lanes,mulComm]; exact mulLower M (numPos M (by decide)) _)
    obtain ⟨ev,es⟩ := Digit.decode M L _ hi' hb
    have e : M.bit Z i ↔ b = M.one := by
      unfold b Polarity.want
      split
      · exact iff_of_true ‹_› rfl
      · exact iff_of_false ‹_› (Signal.zero_lt M).2
    have hx : M.bit (make M w S Z) (coord M (num M 2) i b) := by
      rw [member,varOf,sign,ev,es]; exact ⟨ha,hs,e⟩
    have ht := ((Fill.truth_iff ..).mp (h _ ha hx)).2
    rw [varOf,sign,ev,es] at ht
    exact e.trans ht.symm
  intro he a ha hx
  obtain ⟨_,hs,eq⟩ := (member ..).mp hx
  exact (Fill.truth_iff ..).mpr ⟨ha,(he _ (Project.range M w ha).1 hs).symm.trans eq⟩

end Cube


end FeasibleLowerBounds.Internal.Restriction
