module
public import FeasibleLowerBounds.SignedCube

/-! Enumerate every assignment on a bounded support and pack accepted signed terms without duplicates, including singleton terms. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Cube
open Count
def digitTest (q : ℕ) : OpenFormula [.num,.num,.num,.str] :=
  let k := literal 2 (Γ := [.num,.num,.num,.str])
  let e := LFPNumTerm.var (Γ := [.num,.num,.num,.str]) (.there (.there .here))
  let S := LFPStrTerm.svar (Γ := [.num,.num,.num,.str]) (.there (.there (.there .here)))
  .eqNum (Palette.colorTerm k (Catalogue.term k q e) (Count.term S (.var .here))) .one

def sampleTerm (W : LFPNumTerm Γ) (A : LFPStrTerm Γ) (q : ℕ) (E : LFPNumTerm Γ) :=
  LFPStrTerm.compStr (.var .here) (digitTest q) (.consNum W (.consNum E (.consStr A .nil)))

variable (w : M.Num) (S : M.Str) (q : ℕ)
def sample (e : M.Num) :=
  M.compStrVal (.var .here) (digitTest q) (ScopedEnv.cons w (ScopedEnv.cons e (on M S)))

theorem sample_spec (W : LFPNumTerm Γ) (A : LFPStrTerm Γ) (E : LFPNumTerm Γ) (ρ : Context M Γ) :
    (sampleTerm W A q E).eval M.toLFPInterp ρ =
      sample M (W.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ) q (E.eval M.toLFPInterp ρ) := rfl

theorem sample_iff (e i : M.Num) : M.bit (sample M w S q e) i ↔
    M.lt i w ∧ Pattern.digit M (num M 2) q e (total M S i) = M.one := by
  simp only [sample,M.compStr_bit,digitTest,OpenFormula.Realize,Palette.color_spec,
    Catalogue.term_spec,literal_spec,Count.term_spec]
  rfl

theorem enumerate (hs : M.le (total M S w) (num M q)) (Z : M.Str) :
    ∃ e, M.lt e (num M (2^q)) ∧ same M w S (sample M w S q e) Z := by
  let f := fun j => Polarity.want M Z (Count.select M S w j)
  obtain ⟨e,he,hf⟩ := Pattern.encode M (num M 2) q f (fun _ _ => Polarity.want_lt M _ _)
  rw [numPower]
  refine ⟨e,he,?_⟩
  intro i hi hx
  have hj := index_lt M hi hx
  obtain ⟨_,hb,hh⟩ := select_at M hj
  rw [sample_iff,and_iff_right hi,hf _ (ltLe M hj hs)]
  unfold f
  rw [index_inj M hb hx hh,Polarity.want]
  split
  · exact iff_of_true rfl ‹_›
  exact iff_of_false (Signal.zero_lt M).2 ‹_›

end Cube

namespace PackSigned
open Link
variable (c : Candidates Γ) (ρ : Context M Γ)

theorem valid (w : M.Num) (q : ℕ) (hc : c.fits M ρ) (hw : c.w M ρ = Project.lanes M w)
    (ht : ∀ i, M.lt i (c.n M ρ) → c.ok M ρ i →
      M.le (Count.total M (c.atPos M ρ i) (c.w M ρ)) (num M q) ∧
      Project.consistent M w (c.atPos M ρ i)) :
    History.valid M w (c.h M ρ) (c.table M ρ) q := by
  have each (a : M.Num) (ha : M.lt a (c.h M ρ)) :
      M.le (Link.width M (c.table M ρ) (c.w M ρ) a) (num M q) ∧
      Project.consistent M w (row M (c.table M ρ) (c.w M ρ) a) := by
    obtain ⟨i,hi,_,ri⟩ := c.source M ρ hc ha
    obtain ⟨hi',hx,_⟩ := (c.bit M ρ i).mp hi
    rw [Link.width,ri]
    exact ht i hi' hx
  unfold History.valid SignedReduce.regular CleanSigned.coherent
  rw [← hw]
  refine ⟨⟨?_,fun i hi => (each i hi).1⟩,c.length M ρ,fun i hi => (each i hi).2⟩
  intro a ha b hb eq
  obtain ⟨i,hi,ei,ri⟩ := c.source M ρ hc ha
  obtain ⟨j,hj,ej,rj⟩ := c.source M ρ hc hb
  have he : c.atPos M ρ i = c.atPos M ρ j := by
    rw [← ri,← rj]
    apply Compact.row_ext M _ (Compact.row_short _ _ _ _) (Compact.row_short _ _ _ _)
    intro v hv
    rw [entry,entry,eq v hv]
  obtain rfl := c.unique M ρ hi hj he
  exact ei.symm.trans ej

end PackSigned


end FeasibleLowerBounds.Internal.Restriction
