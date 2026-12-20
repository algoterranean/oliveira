module
public import FeasibleLowerBounds.Avoid

/-! Packing the ordered pairs for a nonstandard sequence of gates. The two input banks contain one bounded family register per gate. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Batch
open Link Digit

abbrev Args := [Sort2.num,.num,.num,.str,.str]
abbrev Cell := Matrix.Cell Args
def s : LFPNumTerm Args := .var .here
def m : LFPNumTerm Args := .var (.there .here)
def n : LFPNumTerm Args := .var (.there (.there .here))
def left : LFPStrTerm Args := .svar (.there (.there (.there .here)))
def right : LFPStrTerm Args := .svar (.there (.there (.there (.there .here))))
def sh : Sub Args Cell := Sub.lift (fun i => .there (.there i))
def fst : LFPNumTerm Cell := .var (.there .here)
def snd : LFPNumTerm Cell := .var .here
def sq := LFPNumTerm.mul m m
def Z := LFPNumTerm.mul s sq
def off := LFPNumTerm.mul m n
def stride := LFPNumTerm.add (.add off m) .one

def reg (X : LFPStrTerm Args) (g : LFPNumTerm Cell) :=
  rowTerm (sh.strT X) (sh.natT stride) g
def size (X : LFPStrTerm Args) (g : LFPNumTerm Cell) :=
  Register.readTerm (sh.natT off) (sh.natT m) (reg X g)
def family (X : LFPStrTerm Args) (g : LFPNumTerm Cell) :=
  Register.getTerm (sh.natT off) (reg X g)
def pair (g e : LFPNumTerm Cell) :=
  let a := size left g
  let b := size right g
  let w := sh.natT n
  Count.combine false w
    (rowTerm (family left g) w (divTerm a b e))
    (rowTerm (family right g) w (remTerm a b e))

def payload : Sigma0BFormula Cell :=
  let g := divTerm (sh.natT s) (sh.natT sq) fst
  let e := remTerm (sh.natT s) (sh.natT sq) fst
  .bit (pair g e) snd

def marked (q : ℕ) : Sigma0BFormula Cell :=
  .and (.not (.leNum (.mul (size left fst) (size right fst)) snd))
    (.eqNum (Count.term (pair fst snd) (sh.natT n)) (Layer.plus .zero (q+1)))

def logTerm := Matrix.term payload n Z
def flagTerm (q : ℕ) := Matrix.term (marked q) sq s

variable (M : VPVModel.{u}) (S T : M.Str) (H C w : M.Num) (q : ℕ)

def data : Context M Args :=
  ScopedEnv.cons H (ScopedEnv.cons C (ScopedEnv.cons w (ScopedEnv.cons S (Count.on M T))))
def cell (i j : M.Num) : Context M Cell :=
  ScopedEnv.cons j (ScopedEnv.cons i (data M S T H C w))
def block := M.mul C C
def slots := M.mul H (block M C)
def record (g : M.Num) := row M S (Reduce.cap M w C) g
def height (g : M.Num) := Reduce.h M w C (record M S C w g)
def table (g : M.Num) := Reduce.rows M w C (record M S C w g)
def bound (g : M.Num) := M.mul (height M S C w g) (height M T C w g)
def joint (g e : M.Num) :=
  let a := height M S C w g
  let b := height M T C w g
  Count.union M w
    (row M (table M S C w g) w (Digit.div M a b e))
    (row M (table M T C w g) w (rem M a b e))

def log := Matrix.make M payload (data M S T H C w) w (slots M H C)
def flags := Matrix.make M (marked q) (data M S T H C w) (block M C) H

theorem pair_spec (g e : LFPNumTerm Cell) (i j : M.Num) :
    (pair g e).eval M.toLFPInterp (cell M S T H C w i j) =
    joint M S T C w (g.eval M.toLFPInterp (cell M S T H C w i j))
      (e.eval M.toLFPInterp (cell M S T H C w i j)) := rfl

theorem log_spec : logTerm.eval M.toLFPInterp (data M S T H C w) = log M S T H C w :=
  Matrix.term_spec M _ _ _ _

theorem flags_spec : (flagTerm q).eval M.toLFPInterp (data M S T H C w) = flags M S T H C w q :=
  Matrix.term_spec M _ _ _ _

theorem mark {g e : M.Num} (hg : M.lt g H) (he : M.lt e (block M C)) :
    M.bit (flags M S T H C w q) (coord M (block M C) g e) ↔
      M.lt e (bound M S T C w g) ∧
      Count.total M (joint M S T C w g e) w = Small.num M (q+1) := by
  rw [flags,Matrix.at_cell _ _ _ _ _ hg he]
  simp only [marked,Sigma0BFormula.Realize,Layer.plus_spec]
  exact and_congr ⟨Descent.notLe M,fun h h' => h.2 (M.b7 _ _ h.1 h')⟩ Iff.rfl

theorem inside {g e : M.Num} (hg : M.lt g H) (he : M.lt e (block M C)) :
    M.lt (coord M (block M C) g e) (slots M H C) := by
  have h := coord_lt M M.zero hg he
  unfold coord at h
  rw [M.b3] at h
  exact h

theorem log_row {g e : M.Num} (hg : M.lt g H) (he : M.lt e (block M C)) :
    row M (log M S T H C w) w (coord M (block M C) g e) = joint M S T C w g e := by
  apply Compact.row_ext M w (Compact.row_short _ _ _ _)
    (leFromBits M fun v hv => ((Count.or_iff _ _ _ _ _).mp hv).1)
  intro v hv
  rw [entry,and_iff_right hv,log,Matrix.at_cell _ _ _ _ _ (inside M H C hg he) hv]
  let i := coord M (block M C) g e
  change M.bit (joint M S T C w (Digit.div M H (block M C) i)
    (rem M H (block M C) i)) v ↔ _
  obtain ⟨hd,hr⟩ := Digit.decode M H (block M C) hg he
  unfold i
  rw [hd,hr]
  rfl

theorem height_le (g : M.Num) : M.le (height M S C w g) C :=
  M.minNum_le (.var (.there .here)) Register.marked
    (ScopedEnv.cons (M.mul C w) (ScopedEnv.cons C (Count.on M (record M S C w g))))

theorem bound_le (g : M.Num) : M.le (bound M S T C w g) (block M C) :=
  M.le_trans (mulMonoR M (height_le M S C w g) _) (mulMonoL M _ (height_le M T C w g))

end Batch

end Internal
end FeasibleLowerBounds
