module
public import FeasibleLowerBounds.OliveiraClique

/-! Monotone gates with rectangular lists of operands. Rows and slots are both model numbers. Each slot reads an earlier row or a local constant or edge. The last row is the output. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Wide
open Link
variable {M : VPVModel.{0}}

structure Circuit (M : VPVModel.{0}) where
  last : M.Num
  endSlot : M.Num
  flags : M.Str
  refs : M.Str
  sources : Source.ListIn M

namespace Circuit
variable (D : Circuit M)

def rows := M.add D.last M.one
def span := M.add D.endSlot M.one
def height := M.mul D.rows D.span
def pos (r j : M.Num) := coord M D.span r j
def tail (r : M.Num) := D.pos r D.endSlot
def ref (r j : M.Num) := Count.first M (row M D.refs D.rows (D.pos r j)) r

def valid (n : M.Num) := ∀ e, M.lt e D.height → Source.valid M n D.sources e

open scoped Classical in
def value (n : M.Num) (G : M.Str) (f : M.Num → Prop) (r j : M.Num) : Prop :=
  if M.lt (D.ref r j) r then f (D.ref r j)
  else M.bit D.sources.mask (D.pos r j) ∧
    Simulation.clique M n G (Source.vertices M n D.sources (D.pos r j))

open scoped Classical in
def gate (n : M.Num) (G : M.Str) (f : M.Num → Prop) (r : M.Num) : Prop :=
  if M.bit D.flags r then ∀ j, M.lt j D.span → D.value n G f r j
  else ∃ j, M.lt j D.span ∧ D.value n G f r j

def evaluates (n : M.Num) (G T : M.Str) :=
  ∀ r, M.lt r D.rows → (M.bit T r ↔ D.gate n G (M.bit T) r)

theorem pos_lt {r j : M.Num} (hr : M.lt r D.rows) (hj : M.lt j D.span) :
    M.lt (D.pos r j) D.height := by
  have e := coord_lt M M.zero hr hj
  unfold coord at e
  rw [M.b3] at e
  exact e

theorem before {r j k : M.Num} (hk : M.lt k r) : M.lt (D.tail k) (D.pos r j) :=
  coord_lt M j hk (succN M D.endSlot)

theorem next (r j : M.Num) : D.pos r (M.add j M.one) = M.add (D.pos r j) M.one :=
  M.b4 _ _

theorem finish : M.add (D.tail D.last) M.one = D.height := by
  unfold tail pos height rows span coord
  rw [succMul,M.b4]

theorem decode {r j : M.Num} (hr : M.lt r D.rows) (hj : M.lt j D.span) :
    Digit.div M D.rows D.span (D.pos r j) = r ∧ Digit.rem M D.rows D.span (D.pos r j) = j :=
  Digit.decode M D.rows D.span hr hj
end Circuit

abbrev Fields := [Sort2.num,.num,.str,.str,.str,.str]
def data (D : Circuit M) : Context M Fields :=
  ScopedEnv.cons D.last (ScopedEnv.cons D.endSlot (ScopedEnv.cons D.flags
    (ScopedEnv.cons D.refs (ScopedEnv.cons D.sources.mask (Count.on M D.sources.entries)))))

def rows : LFPNumTerm Fields := .add (.var .here) .one
def span : LFPNumTerm Fields := .add (.var (.there .here)) .one
def height : LFPNumTerm Fields := .mul rows span
def sources : LFPStrTerm Fields := .svar (.there (.there (.there (.there .here))))
def entries : LFPStrTerm Fields := .svar (.there (.there (.there (.there (.there .here)))))

abbrev Line := .num :: Fields
abbrev Cell := .num :: Line
def tag : OpenFormula Line :=
  let r := Digit.divTerm (.add (.var (.there .here)) .one)
    (.add (.var (.there (.there .here))) .one) (.var .here)
  .bit (.svar (.there (.there (.there .here)))) r

def j : LFPNumTerm Cell := .var .here
def e : LFPNumTerm Cell := .var (.there .here)
def m : LFPNumTerm Cell := .add (.var (.there (.there .here))) .one
def b : LFPNumTerm Cell := .var (.there (.there (.there .here)))
def t : LFPNumTerm Cell := .add b .one

def left : OpenFormula Cell :=
  .and (.eqNum (.add j .one) e)
    (.or (.eqNum e (.mul m t)) (.not (.eqNum (Digit.remTerm m t e) .zero)))

def right : OpenFormula Cell :=
  let r := Digit.divTerm m t e
  let a := Count.firstTerm (rowTerm (.svar (.there (.there (.there (.there (.there .here)))))) m e) r
  .and (.leNum (.add a .one) r) (.eqNum j (.add (.mul a t) b))

def bank (p : OpenFormula Cell) :=
  Mark.term (Weighted.Data.shift.natT height) p

def expansion : Description Fields :=
  let flags := Mark.term height tag
  ⟨height,flags,Tabulate.term (bank left) height (.add height .one),
    Tabulate.term (bank right) height height,flags,Partial.ones .zero,sources,entries⟩

def expand (D : Circuit M) := expansion.read M (data D)

end Wide

end FeasibleLowerBounds.Internal.Oliveira
