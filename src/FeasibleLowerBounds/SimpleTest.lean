module
public import FeasibleLowerBounds.Ordinary

/-! Test the graph promise inside the open formula. Each bounded universal is the absence of a first counterexample, using the existing minimization program. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Graph

def allBelow (t : LFPNumTerm Γ) (p : OpenFormula (.num :: Γ)) : OpenFormula Γ :=
  .not (Matrix.someBelow t (.not p))

def up : Sub Γ (.num :: Γ) := Sub.lift (fun i => .there i)
def up2 : Sub Γ (.num :: .num :: Γ) := Sub.lift (fun i => .there (.there i))

def diagonal (w : LFPNumTerm Γ) (G : LFPStrTerm Γ) : OpenFormula (.num :: Γ) :=
  let x := LFPNumTerm.var (Γ := .num :: Γ) .here
  .not (.bit (up.strT G) (.add (.mul x (up.natT w)) x))

def symmetric (w : LFPNumTerm Γ) (G : LFPStrTerm Γ) : OpenFormula (.num :: .num :: Γ) :=
  let x := LFPNumTerm.var (Γ := .num :: .num :: Γ) (.there .here)
  let y := LFPNumTerm.var (Γ := .num :: .num :: Γ) .here
  let a := OpenFormula.bit (up2.strT G) (.add (.mul x (up2.natT w)) y)
  let b := OpenFormula.bit (up2.strT G) (.add (.mul y (up2.natT w)) x)
  .and (.imp a b) (.imp b a)

def simpleTest (w : LFPNumTerm Γ) (G : LFPStrTerm Γ) : OpenFormula Γ :=
  .and (.leNum (.len G) (.mul w w))
    (.and (allBelow w (diagonal w G)) (allBelow w (allBelow (up.natT w) (symmetric w G))))

variable (M : VPVModel.{u}) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp

theorem allBelow_iff (t : LFPNumTerm Γ) (p : OpenFormula (.num :: Γ)) :
    (allBelow t p).Realize E ρ ↔
      ∀ x, M.lt x (t.eval E ρ) → p.Realize E (ScopedEnv.cons x ρ) := by
  simp only [allBelow,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,not_not]

theorem simpleTest_iff (w : LFPNumTerm Γ) (G : LFPStrTerm Γ) :
    (simpleTest w G).Realize E ρ ↔ simple M (w.eval E ρ) (G.eval E ρ) := by
  simp only [simpleTest,OpenFormula.Realize,LFPNumTerm.eval,allBelow_iff,simple]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun x => imp_congr Iff.rfl ?_)
    (forall_congr' fun x => imp_congr Iff.rfl (forall_congr' fun y => ?_)))
  · have h : up.Matches E (ScopedEnv.cons x ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
    simp only [diagonal,OpenFormula.Realize,LFPNumTerm.eval,h.evalS,h.evalN]
    rfl
  · have h : up.Matches E (ScopedEnv.cons x ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
    have g : up2.Matches E (ScopedEnv.cons y (ScopedEnv.cons x ρ)) ρ :=
      ⟨fun _ => rfl,fun _ => rfl⟩
    rw [h.evalN]
    apply imp_congr Iff.rfl
    simp only [symmetric,OpenFormula.Realize,LFPNumTerm.eval,g.evalS,g.evalN]
    exact ⟨fun p => ⟨p.1,p.2⟩,fun p => ⟨p.mp,p.mpr⟩⟩

end Graph

end Internal
end FeasibleLowerBounds
