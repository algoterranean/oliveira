module
public import FeasibleLowerBounds.Pipeline

/-! Boolean evaluation independent of the family construction. Both scans use identical topological wiring. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Signal
open Link

def word (φ : OpenFormula Γ) : LFPStrTerm Γ :=
  Mark.term .one (Branch.lifted φ)

def applyOp (d : Bool) (a b : OpenFormula Γ) :=
  if d then OpenFormula.and a b else OpenFormula.or a b

def ops : Fold.Ops [] := fun d =>
  word (applyOp d (.bit (.svar .here) .zero) (.bit (.svar (.there .here)) .zero))

def term (H : LFPNumTerm Γ) (F L R X Y : LFPStrTerm Γ) :=
  Fold.term ops H .one F L R X Y Sub.empty

variable (M : VPVModel.{u})

def on (S : M.Str) := M.bit S M.zero

theorem zero_lt : M.lt M.zero M.one := by
  have hh := succN M M.zero
  rwa [zeroAdd] at hh

theorem word_spec (φ : OpenFormula Γ) (ρ : Context M Γ) :
    on M ((word φ).eval M.toLFPInterp ρ) ↔ φ.Realize M.toLFPInterp ρ := by
  have he : (Sub.lift (fun v => .there v) : Sub Γ (.num :: Γ)).Matches M.toLFPInterp
      (ScopedEnv.cons M.zero ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  rw [on,word,Mark.spec,Mark.bit]
  exact (and_iff_right (zero_lt M)).trans (he.realize φ)

theorem short (φ : OpenFormula Γ) (ρ : Context M Γ) :
    M.le (M.len ((word φ).eval M.toLFPInterp ρ)) M.one := by
  rw [word,Mark.spec]
  exact M.compStr_len_le _ _ _

theorem operate (d : Bool) (S T : M.Str) :
    on M (Fold.operate ops (M := M) ScopedEnv.empty d S T) ↔ Raw.gate d (on M S) (on M T) := by
  rw [Fold.operate,ops,word_spec]
  cases d <;> rfl

theorem monotone (d : Bool) {sa sb ta tb : Prop} (ha : sa → ta) (hb : sb → tb) :
    Raw.gate d sa sb → Raw.gate d ta tb := by
  cases d
  · exact Or.imp ha hb
  exact And.imp ha hb

variable (D : Net M) (X Y : M.Str)
def run := Fold.run ops D M.one X Y ScopedEnv.empty

theorem term_spec (H : LFPNumTerm Γ) (F L R A B : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term H F L R A B).eval M.toLFPInterp ρ =
    run M ⟨H.eval M.toLFPInterp ρ,F.eval M.toLFPInterp ρ,L.eval M.toLFPInterp ρ,
      R.eval M.toLFPInterp ρ⟩ (A.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ) :=
  Fold.term_spec _ _ _ _ _ _ _ _ _ _ _ (Sub.empty_match M ρ)

local notation "T" => run M D X Y
def gate (i : M.Num) := on M (row M T M.one i)
def lhs (i : M.Num) := on M (D.lhs M.one X T i)
def rhs (i : M.Num) := on M (D.rhs M.one Y T i)
def accept := on M (D.out M.one X T)

theorem equation {i : M.Num} (hi : M.lt i D.H) :
    gate M D X Y i ↔ Raw.gate (D.op i) (lhs M D X Y i) (rhs M D X Y i) := by
  have he := Fold.exact_row ops D M.one X Y ScopedEnv.empty hi (by
    dsimp only [Fold.operate,ops]
    exact short M _ _)
  unfold gate run
  rw [he,operate]
  rfl

end Signal

end Internal
end FeasibleLowerBounds
