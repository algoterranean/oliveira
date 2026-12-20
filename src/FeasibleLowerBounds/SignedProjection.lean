module
public import FeasibleLowerBounds.SignedChoiceProof

/-! Project two signed columns per variable to one support and one polarity mask. Projection never increases cardinality. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Project
open Link Count Incidence

def lanes (w : M.Num) := M.mul w (num M 2)
def laneTerm (W : LFPNumTerm Γ) := LFPNumTerm.mul W (literal 2)
variable (w : M.Num) (X : M.Str)
local notation "L" => lanes M w

def sign (a : M.Num) := Digit.rem M L (num M 2) a
def consistent := ∀ a, M.lt a L → M.bit X a → ∀ b, M.lt b L → M.bit X b →
  varOf M L a = varOf M L b → a = b

theorem range {a : M.Num} (ha : M.lt a L) :
    M.lt (varOf M L a) w ∧ M.lt (sign M w a) (num M 2) := by
  obtain ⟨hi,hj,e⟩ := Digit.split M w (num M 2) a ha
  have hi' := ltLe M hi (show M.le w L by
    rw [lanes,mulComm]; exact mulLower M (numPos M (by decide)) _)
  have h := Digit.decode M L _ hi' hj
  rw [e] at h
  rw [varOf,sign,h.1,h.2]
  exact ⟨hi,hj⟩

def locate : Sigma0BFormula (Matrix.Cell [.num]) :=
  .eqNum (Digit.divTerm (.var (.there (.there .here))) (literal 2) (.var .here)) (.var (.there .here))

def graph := Matrix.make M locate (Incidence.env M L) L w

theorem graph_iff {i a : M.Num} (hi : M.lt i w) (ha : M.lt a L) :
    M.bit (graph M w) (coord M L i a) ↔ varOf M L a = i := by
  rw [graph,Matrix.at_cell M _ _ _ _ hi ha]
  simp only [locate,Sigma0BFormula.Realize,Digit.div_spec,literal_spec]
  rfl

def test (signed : Bool) : OpenFormula [.num,.num,.num,.str] :=
  let a := LFPNumTerm.var (Γ := [.num,.num,.num,.num,.str]) .here
  let n := LFPNumTerm.var (Γ := [.num,.num,.num,.num,.str]) (.there (.there (.there .here)))
  let i := LFPNumTerm.var (Γ := [.num,.num,.num,.num,.str]) (.there .here)
  let X := LFPStrTerm.svar (Γ := [.num,.num,.num,.num,.str]) (.there (.there (.there (.there .here))))
  Matrix.someBelow (.var (.there (.there .here))) (.and (.bit X a)
    (.and (.eqNum (Digit.divTerm n (literal 2) a) i)
      (.imp (.eqNum (literal signed.toNat) .one) (.eqNum (Digit.remTerm n (literal 2) a) .one))))

def term (W : LFPNumTerm Γ) (A : LFPStrTerm Γ) (s : Bool) :=
  LFPStrTerm.compStr (.var .here) (test s) (.consNum W (.consNum (laneTerm W) (.consStr A .nil)))

def mask (s : Bool) := M.compStrVal (.var .here) (test s) (ScopedEnv.cons w (ScopedEnv.cons L (on M X)))

theorem term_spec (W : LFPNumTerm Γ) (A : LFPStrTerm Γ) (s : Bool) (ρ : Context M Γ) :
    (term W A s).eval M.toLFPInterp ρ =
      mask M (W.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ) s := by
  simp only [term,LFPStrTerm.eval,TermEnv.eval,laneTerm,LFPNumTerm.eval,literal_spec]
  rfl

theorem mask_iff (s : Bool) (i : M.Num) : M.bit (mask M w X s) i ↔ M.lt i w ∧
    ∃ a, M.lt a L ∧ M.bit X a ∧ varOf M L a = i ∧ (s = true → sign M w a = M.one) := by
  rw [mask,M.compStr_bit]
  have h : num M s.toNat = M.one ↔ s = true := by
    cases s
    · exact iff_of_false (Signal.zero_lt M).2 (by decide)
    · exact iff_of_true (Small.one M) rfl
  simp only [test,Matrix.someBelow_iff,OpenFormula.Realize,Digit.div_spec,Digit.rem_spec,
    literal_spec,LFPNumTerm.eval,h]
  rfl

theorem support (i : M.Num) : M.bit (mask M w X false) i ↔
    ∃ a, M.lt a L ∧ M.bit X a ∧ varOf M L a = i := by
  rw [mask_iff]
  exact ⟨fun ⟨_,a,ha,hx,e,_⟩ => ⟨a,ha,hx,e⟩,fun ⟨a,ha,hx,e⟩ =>
    ⟨e ▸ (range M w ha).1,a,ha,hx,e,by simp⟩⟩

theorem width : M.le (total M (mask M w X false) w) (total M X L) := by
  have h := Mask.coverRows M (graph M w) (mask M w X false) X L w M.one
    (by
      intro a ha _
      apply singleton M
      intro i hi hx j hj hy
      have e := (graph_iff M w hi ha).mp ((Mask.col_iff M _ _ _ _ _ hi ha).mp hx).2.2
      exact e.symm.trans ((graph_iff M w hj ha).mp ((Mask.col_iff M _ _ _ _ _ hj ha).mp hy).2.2))
    (by
      intro i hi hx
      obtain ⟨a,ha,hx,e⟩ := (support M w X i).mp hx
      exact ⟨a,ha,hx,(graph_iff M w hi ha).mpr e⟩)
  rw [mulComm,mulOne] at h
  exact h

theorem polarity (hc : consistent M w X) {a : M.Num} (ha : M.lt a L) (hx : M.bit X a) :
    Polarity.want M (mask M w X true) (varOf M L a) = sign M w a := by
  rw [Polarity.want]
  split
  · rename_i h
    obtain ⟨_,b,hb,hb',e,hpos⟩ := (mask_iff M w X true _).mp h
    rw [hc b hb hb' a ha hx e] at hpos
    exact (hpos rfl).symm
  rename_i h
  obtain ⟨i,hi,he⟩ := Small.below M (range M w ha).2.1
  have hn : i < 2 := Nat.lt_of_le_of_ne hi fun e => (range M w ha).2.2 (by rw [he,e])
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact he.symm
  exfalso
  exact h ((mask_iff ..).mpr ⟨(range M w ha).1,a,ha,hx,rfl,fun _ => he.trans (Small.one M)⟩)

end Project


end FeasibleLowerBounds.Internal.Restriction
