module
public import FeasibleLowerBounds.OliveiraBinary

/-! A sequential evaluator for the original ordered AND, OR and NOT equations. The update is independent of both the depth bound and the restriction construction. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Cone
open Link
open Weighted.Data (shift_matches)
open Ordered (wire every)
open _root_.FeasibleLowerBounds.Internal.Small (num)
variable (M : VPVModel.{0}) (η : Context M Ordered.Six)
local notation "D" => Ordered.matrix
local notation "E" => M.toLFPInterp
local notation "w" => Ordered.matrix.width.eval E η
local notation "g" => Ordered.matrix.gates.eval E η
local notation "b" => M.add w (num M 2)
local notation "s" => M.add b g
local notation "o" => Ordered.output.eval E η
local notation "T" => Ordered.matrix.edges.eval E η
local notation "K" => Ordered.matrix.neg.eval E η

abbrev Eight := Sort2.str :: AC.Seven
def data (i : ScopedVar Ordered.Six .str) : LFPStrTerm Eight := .svar (.there (.there i))
def C : Ordered Eight :=
  ⟨.len (data .here),.len (data (.there .here)),data (.there (.there .here)),
    data (.there (.there (.there .here))),data (.there (.there (.there (.there .here))))⟩
def x : LFPStrTerm Eight := .svar (.there .here)
def y : LFPStrTerm Eight := .svar .here
def next : OpenFormula (.num :: Eight) :=
  let hn := OpenFormula.bit (Weighted.Data.shift.strT C.neg) wire
  let child := Chain.pointer (Weighted.Data.shift.natT C.size) (Weighted.Data.shift.strT C.edges) wire
  .and (.imp (.not C.isGate) (C.inputTest x))
    (.imp C.isGate (.and (.imp hn (.not (.bit (Weighted.Data.shift.strT y) child)))
      (.imp (.not hn) (C.logicTest y))))

def step : LFPStrTerm (History.Stage AC.Seven) := Signal.word next
def args (z Y : M.Str) : Context M Eight := ScopedEnv.cons Y (AC.env M η z)
def bit (z Y : M.Str) (i : M.Num) :=
  (¬M.le b i → (D).source M η i z) ∧
  (M.le b i → (M.bit K i → ¬M.bit Y (Chain.child M s T i)) ∧
    (¬M.bit K i → (D).gateValue M η i (M.bit Y)))

theorem next_iff (z Y : M.Str) (i : M.Num) :
    next.Realize E (ScopedEnv.cons i (args M η z Y)) ↔ bit M η z Y i := by
  simp only [next,OpenFormula.Realize,Ordered.input_iff,Ordered.gate_iff,
    Ordered.logic_iff,Chain.pointer_spec,(shift_matches M (args M η z Y) i).evalN,
    (shift_matches M (args M η z Y) i).evalS,Ordered.size_spec]
  rfl

theorem update (z Y : M.Str) (i j : M.Num) :
    M.bit (History.compute step M (AC.env M η z) i Y) j ↔ M.lt j M.one ∧ bit M η z Y i := by
  have he : (Sub.lift (fun v => .there v) : Sub (.num :: Eight) (.num :: .num :: Eight)).Matches
      E (ScopedEnv.cons j (ScopedEnv.cons i (args M η z Y))) (ScopedEnv.cons i (args M η z Y)) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  change M.bit ((Signal.word next).eval E (ScopedEnv.cons i (args M η z Y))) j ↔ _
  rw [Signal.word,Mark.spec,Mark.bit,Branch.lifted,he.realize,next_iff]
  rfl

theorem unit (U : M.Str) (i : M.Num) :
    Signal.on M (row M U M.one i) ↔ M.bit U i := by
  rw [Signal.on,entry,coord,mulOne,M.b3,and_iff_right (Signal.zero_lt M)]

theorem earlier (ho : (D).ordered M η) (z : M.Str) {i : M.Num} (hi : M.lt i s) :
    History.localAt step M (AC.env M η z) M.one i := by
  intro U V he
  have ih (j) (hj : M.lt j i) : M.bit U j ↔ M.bit V j := by
    rw [← unit,← unit M V,he j hj]
  apply M.str_ext
  intro l
  rw [update,update]
  apply and_congr Iff.rfl
  unfold bit
  exact and_congr Iff.rfl (imp_congr_right fun hb =>
    and_congr (imp_congr_right fun hn => not_congr (ih _ ((ho _ hi).1 hn).2.1))
      (imp_congr_right fun _ => Ordered.gate_congr M D η fun j hj e =>
        ih _ ((ho _ hi).2 hb j hj e)))


def full : LFPStrTerm AC.Seven := History.term step .one AC.C.size (Sub.lift (fun i => i))
def values (z : M.Str) := full.eval E (AC.env M η z)

theorem values_eq (z : M.Str) :
    values M η z = History.run step M (AC.env M η z) M.one s := by
  have h : (Sub.lift (fun i => i) : Sub AC.Seven AC.Seven).Matches E
      (AC.env M η z) (AC.env M η z) := ⟨fun _ => rfl,fun _ => rfl⟩
  rw [values,full,History.term_spec _ M _ _ _ _ _ h,Ordered.size_spec]
  rfl

theorem total (ho : (D).ordered M η) (z : M.Str) :
    (D).evaluates M η z (values M η z) := by
  intro i hi
  have e : M.bit (values M η z) i ↔ bit M η z (values M η z) i := by
    rw [values_eq,← unit,History.exact_row _ _ _ _ hi (earlier M η ho z hi)
      (Signal.short M next _),Signal.on,update,and_iff_right (Signal.zero_lt M)]
  rw [e]
  unfold bit
  refine ⟨fun hb => ?_,fun hb hn => ?_,fun hb hn => ?_⟩
  · simp [hb]
  · simp [hb,hn]
  · simp [hb,hn]


end Cone

end FeasibleLowerBounds.Internal.Oliveira
