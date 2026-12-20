module
public import FeasibleLowerBounds.GateScan

/-! Tabulation of any bounded string expression and materialization of the input registers of all gates. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Tabulate
open Link

variable (f : LFPStrTerm (.num :: Γ))
def test : Sigma0BFormula (Matrix.Cell Γ) :=
  .bit ((Sub.lift (fun i => .there i)).strT f) (.var .here)

def term (w h : LFPNumTerm Γ) := Matrix.term (test f) w h

variable (M : VPVModel.{u}) (ρ : Context M Γ) (w h : M.Num)
def table := Matrix.make M (test f) ρ w h

theorem term_spec (W H : LFPNumTerm Γ) :
    (term f W H).eval M.toLFPInterp ρ =
    table f M ρ (W.eval M.toLFPInterp ρ) (H.eval M.toLFPInterp ρ) :=
  Matrix.term_spec _ _ _ _ _

theorem atRow {i : M.Num} (hi : M.lt i h)
    (hl : M.le (M.len (f.eval M.toLFPInterp (ScopedEnv.cons i ρ))) w) :
    row M (table f M ρ w h) w i = f.eval M.toLFPInterp (ScopedEnv.cons i ρ) := by
  apply Compact.row_ext M w (Compact.row_short _ _ _ _) hl
  intro j hj
  have hh : (Sub.lift (fun v => .there v) : Sub (.num :: Γ) (Matrix.Cell Γ)).Matches
      M.toLFPInterp (ScopedEnv.cons j (ScopedEnv.cons i ρ)) (ScopedEnv.cons i ρ) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  rw [entry,and_iff_right hj,table,Matrix.at_cell _ _ _ _ _ hi hj,test,Sigma0BFormula.Realize,hh.evalS]
  rfl

end Tabulate

namespace Wire
abbrev Args := [Sort2.num,.num,.str,.str,.str]
abbrev Stage := Sort2.num :: Args
def read : LFPStrTerm Stage :=
  let n := LFPNumTerm.var (Γ := Stage) (.there .here)
  let v := LFPNumTerm.var (Γ := Stage) (.there (.there .here))
  let D := LFPStrTerm.svar (Γ := Stage) (.there (.there (.there .here)))
  let X := LFPStrTerm.svar (Γ := Stage) (.there (.there (.there (.there .here))))
  let T := LFPStrTerm.svar (Γ := Stage) (.there (.there (.there (.there (.there .here)))))
  portTerm n v D X T (.var .here)
def tab := Tabulate.term read (.var (.there .here)) (.var .here)
def materialize (H W : LFPNumTerm Γ) (D X T : LFPStrTerm Γ) :=
  let σ := Sub.pushN H (Sub.pushN W (Sub.pushS D (Sub.pushS X (Sub.pushS T Sub.empty))))
  σ.strT tab

variable (M : VPVModel.{u}) (H v : M.Num) (D X T : M.Str)
def data : Context M Args :=
  ScopedEnv.cons H (ScopedEnv.cons v (ScopedEnv.cons D (ScopedEnv.cons X (Count.on M T))))
def bank := Tabulate.table read M (data M H v D X T) v H

theorem materialize_spec (h w : LFPNumTerm Γ) (d x t : LFPStrTerm Γ) (ρ : Context M Γ) :
    (materialize h w d x t).eval M.toLFPInterp ρ =
      bank M (h.eval M.toLFPInterp ρ) (w.eval M.toLFPInterp ρ)
        (d.eval M.toLFPInterp ρ) (x.eval M.toLFPInterp ρ) (t.eval M.toLFPInterp ρ) := by
  have hh := ((((Sub.empty_match M ρ).pushS t).pushS x).pushS d).pushN w
  rw [materialize,(hh.pushN h).evalS,tab,Tabulate.term_spec]
  rfl

theorem bank_row {i : M.Num} (hi : M.lt i H) :
    Link.row M (bank M H v D X T) v i = port M H v D X T i :=
  Tabulate.atRow read M (data M H v D X T) v H hi (short M H v D X T i)

end Wire

end Internal
end FeasibleLowerBounds
