module
public import FeasibleLowerBounds.History

/-! Topological wires. A set bit names an earlier gate. If no earlier gate is named, use the local source. The extra left port at H is the output. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Wire
open Link

def indexTerm (H : LFPNumTerm Γ) (D : LFPStrTerm Γ) (i : LFPNumTerm Γ) :=
  Count.firstTerm (rowTerm D H i) i

def portTerm (H w : LFPNumTerm Γ) (D X T : LFPStrTerm Γ) (i : LFPNumTerm Γ) :=
  let j := indexTerm H D i
  Branch.term j i (rowTerm T w j) (rowTerm X w i)

variable (M : VPVModel.{u}) (H w : M.Num) (D X T : M.Str) (i : M.Num)
def index := Count.first M (row M D H i) i
def port :=
  let j := index M H D i
  Branch.select M j i (row M T w j) (row M X w i)

theorem port_spec (n v : LFPNumTerm Γ) (A B U : LFPStrTerm Γ) (k : LFPNumTerm Γ)
    (ρ : Context M Γ) :
    (portTerm n v A B U k).eval M.toLFPInterp ρ =
    port M (n.eval M.toLFPInterp ρ) (v.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ)
      (B.eval M.toLFPInterp ρ) (U.eval M.toLFPInterp ρ) (k.eval M.toLFPInterp ρ) := rfl

theorem earlier (h : M.lt (index M H D i) i) :
    port M H w D X T i = row M T w (index M H D i) := Branch.yes _ _ _ h

theorem external (h : ¬M.lt (index M H D i) i) :
    port M H w D X T i = row M X w i := Branch.no _ _ _ h

theorem prior (U : M.Str) (h : ∀ j, M.lt j i → row M T w j = row M U w j) :
    port M H w D X T i = port M H w D X U i := by
  by_cases hb : M.lt (index M H D i) i
  · rw [earlier _ _ _ _ _ _ _ hb,earlier _ _ _ _ _ _ _ hb,h _ hb]
  rw [external _ _ _ _ _ _ _ hb,external _ _ _ _ _ _ _ hb]

theorem casesOn (A : M.Str → Prop) (h : ∀ j, M.lt j i → A (row M T w j))
    (hx : A (row M X w i)) : A (port M H w D X T i) := by
  by_cases hb : M.lt (index M H D i) i
  · rw [earlier _ _ _ _ _ _ _ hb]; exact h _ hb
  rw [external _ _ _ _ _ _ _ hb]; exact hx

theorem short : M.le (M.len (port M H w D X T i)) w :=
  casesOn M H w D X T i (fun Z => M.le (M.len Z) w) (fun j _ => Compact.row_short M w T j) (Compact.row_short M w X i)

theorem relate (v : M.Num) (Y U : M.Str) (R : M.Str → M.Str → Prop)
    (h : ∀ j, M.lt j i → R (row M T w j) (row M U v j))
    (hx : R (row M X w i) (row M Y v i)) :
    R (port M H w D X T i) (port M H v D Y U i) := by
  by_cases hb : M.lt (index M H D i) i
  · rw [earlier _ _ _ _ _ _ _ hb,earlier _ _ _ _ _ _ _ hb]
    exact h _ hb
  rw [external _ _ _ _ _ _ _ hb,external _ _ _ _ _ _ _ hb]
  exact hx

end Wire

structure Net (M : VPVModel.{u}) where
  H : M.Num
  tag : M.Str
  L : M.Str
  R : M.Str

namespace Net
variable {M : VPVModel.{u}} (D : Net M)
open Classical in
noncomputable def op (i : M.Num) : Bool := if M.bit D.tag i then true else false

theorem op_and (i : M.Num) (h : M.bit D.tag i) : D.op i = true := by simp [op,h]
theorem op_or (i : M.Num) (h : ¬M.bit D.tag i) : D.op i = false := by simp [op,h]

def lhs (w : M.Num) (X T : M.Str) (i : M.Num) := Wire.port M D.H w D.L X T i
def rhs (w : M.Num) (Y T : M.Str) (i : M.Num) := Wire.port M D.H w D.R Y T i
def out (w : M.Num) (X T : M.Str) := D.lhs w X T D.H

end Net

end Internal
end FeasibleLowerBounds
