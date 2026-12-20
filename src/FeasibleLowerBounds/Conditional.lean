module
public import FeasibleLowerBounds.Layer

/-! Choosing a string by an open test, including the case of empty strings. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Branch
variable (M : VPVModel.{u}) (φ : OpenFormula Γ) (ρ : Context M Γ)

def lifted (φ : OpenFormula Γ) : OpenFormula (.num :: Γ) :=
  (Sub.lift (fun v => .there v)).propT φ

def flag (φ : OpenFormula Γ) := LFPNumTerm.minNum .one (lifted φ)
  (Sub.lift (fun v => v)).tuple

def cond (φ : OpenFormula Γ) (X Y : LFPStrTerm Γ) :=
  term (flag φ) .one X Y

theorem flag_iff :
    M.lt ((flag φ).eval M.toLFPInterp ρ) M.one ↔ φ.Realize M.toLFPInterp ρ := by
  have he : (Sub.lift (fun v => v)).Matches M.toLFPInterp ρ ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  have h (i : M.Num) :
      (lifted φ).Realize M.toLFPInterp (ScopedEnv.cons i ρ) ↔ φ.Realize M.toLFPInterp ρ := by
    have hh : (Sub.lift (fun v => .there v) : Sub Γ (.num :: Γ)).Matches M.toLFPInterp
        (ScopedEnv.cons i ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
    exact hh.realize _
  rw [flag,LFPNumTerm.eval,he.tuple]
  refine ⟨fun hl => (h _).mp (M.minNum_sat .one (lifted φ) ρ hl),fun hh =>
    ⟨M.minNum_le .one (lifted φ) ρ,fun hn => ?_⟩⟩
  have hlt := succN M M.zero
  rw [zeroAdd] at hlt
  exact M.minNum_minimal .one (lifted φ) ρ M.zero (hn.symm ▸ hlt) ((h _).mpr hh)

theorem cond_yes (X Y : LFPStrTerm Γ) (h : φ.Realize M.toLFPInterp ρ) :
    (cond φ X Y).eval M.toLFPInterp ρ = X.eval M.toLFPInterp ρ :=
  (term_spec _ _ _ _ _ _).trans (yes M _ _ ((flag_iff M φ ρ).mpr h))

theorem cond_no (X Y : LFPStrTerm Γ) (h : ¬ φ.Realize M.toLFPInterp ρ) :
    (cond φ X Y).eval M.toLFPInterp ρ = Y.eval M.toLFPInterp ρ :=
  (term_spec _ _ _ _ _ _).trans (no M _ _ (mt (flag_iff M φ ρ).mp h))

end Branch

end Internal
end FeasibleLowerBounds
