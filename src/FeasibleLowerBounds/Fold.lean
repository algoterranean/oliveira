module
public import FeasibleLowerBounds.Wire

/-! Run the same topological circuit with any pair of VPV gate operations. The two banks of local inputs can depend on the interpretation. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Fold

abbrev Ops (Γ : List Sort2) := Bool → LFPStrTerm (.str :: .str :: Γ)
abbrev Args (Γ : List Sort2) := Sort2.num :: .num :: .str :: .str :: .str :: .str :: .str :: Γ
abbrev Stage (Γ : List Sort2) := History.Stage (Args Γ)

def ht : LFPNumTerm (Args Γ) := .var .here
def width : LFPNumTerm (Args Γ) := .var (.there .here)
def tag : LFPStrTerm (Args Γ) := .svar (.there (.there .here))
def L : LFPStrTerm (Args Γ) := .svar (.there (.there (.there .here)))
def R : LFPStrTerm (Args Γ) := .svar (.there (.there (.there (.there .here))))
def X0 : LFPStrTerm (Args Γ) := .svar (.there (.there (.there (.there (.there .here)))))
def Y0 : LFPStrTerm (Args Γ) := .svar (.there (.there (.there (.there (.there (.there .here))))))
def sh : Sub (Args Γ) (Stage Γ) := Sub.lift (fun i => .there (.there i))
def pos : LFPNumTerm (Stage Γ) := .var .here
def buf : LFPStrTerm (Stage Γ) := .svar (.there .here)

def port (D X : LFPStrTerm (Args Γ)) := Wire.portTerm (sh.natT ht) (sh.natT width)
  (sh.strT D) (sh.strT X) buf pos

def supply : Sub (.str :: .str :: Γ) (Stage Γ) :=
  Sub.pushS (port L X0) (Sub.pushS (port R Y0)
    (Sub.lift (fun i => .there (.there (paramsIndex i)))))
where
  paramsIndex {s} (i : ScopedVar Γ s) : ScopedVar (Args Γ) s :=
    .there (.there (.there (.there (.there (.there (.there i))))))

variable (f : Ops Γ)
def step : LFPStrTerm (Stage Γ) :=
  Branch.cond (.bit (sh.strT tag) pos) (supply.strT (f true)) (supply.strT (f false))
def program := History.term (step f) width ht (Sub.lift (fun i => i))

variable {M : VPVModel.{u}} (D : Net M) (v : M.Num) (X Y : M.Str) (ρ : Context M Γ)
def data : Context M (Args Γ) := ScopedEnv.cons D.H (ScopedEnv.cons v
  (ScopedEnv.cons D.tag (ScopedEnv.cons D.L (ScopedEnv.cons D.R
    (ScopedEnv.cons X (ScopedEnv.cons Y ρ))))))

def run := History.run (step f) M (data D v X Y ρ) v D.H
def operate (d : Bool) (A B : M.Str) :=
  (f d).eval M.toLFPInterp (ScopedEnv.cons A (ScopedEnv.cons B ρ))

theorem program_spec :
    (program f).eval M.toLFPInterp (data D v X Y ρ) = run f D v X Y ρ :=
  History.term_spec _ _ _ _ _ _ _ ⟨fun _ => rfl,fun _ => rfl⟩

theorem supply_spec (i : M.Num) (T : M.Str) :
    supply.Matches M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons T (data D v X Y ρ)))
      (ScopedEnv.cons (D.lhs v X T i) (ScopedEnv.cons (D.rhs v Y T i) ρ)) := by
  let σ : Sub Γ (Stage Γ) :=
    Sub.lift (fun j => .there (.there (.there (.there (.there (.there (.there (.there (.there j)))))))))
  have he : σ.Matches M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons T (data D v X Y ρ))) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  exact (he.pushS (port R Y0)).pushS (port L X0)

theorem step_spec (i : M.Num) (T : M.Str) :
    History.compute (step f) M (data D v X Y ρ) i T =
      operate f ρ (D.op i) (D.lhs v X T i) (D.rhs v Y T i) := by
  have he := supply_spec D v X Y ρ i T
  let φ : OpenFormula (Stage Γ) := .bit (sh.strT tag) pos
  let η : Context M (Stage Γ) := ScopedEnv.cons i (ScopedEnv.cons T (data D v X Y ρ))
  unfold History.compute step
  by_cases hh : M.bit D.tag i
  · rw [D.op_and i hh,Branch.cond_yes M φ η _ _ hh,he.evalS]
    rfl
  rw [D.op_or i hh,Branch.cond_no M φ η _ _ hh,he.evalS]
  rfl

theorem localAt (i : M.Num) : History.localAt (step f) M (data D v X Y ρ) v i := by
  intro U V h
  rw [step_spec,step_spec,Net.lhs,Net.lhs,Net.rhs,Net.rhs,
    Wire.prior M D.H v D.L X U i V h,Wire.prior M D.H v D.R Y U i V h]

theorem equation {i : M.Num} (hi : M.lt i D.H) :
    let T := run f D v X Y ρ
    Link.row M T v i = Register.get M v
      (operate f ρ (D.op i) (D.lhs v X T i) (D.rhs v Y T i)) := by
  have he := History.equation _ _ _ _ hi (localAt f D v X Y ρ i)
  dsimp only at he
  rw [step_spec] at he
  exact he


def call (H W : LFPNumTerm Δ) (tag L R X Y : LFPStrTerm Δ) (σ : Sub Γ Δ) :=
  Sub.pushN H (Sub.pushN W (Sub.pushS tag (Sub.pushS L
    (Sub.pushS R (Sub.pushS X (Sub.pushS Y σ))))))

def term (H W : LFPNumTerm Δ) (tag L R X Y : LFPStrTerm Δ) (σ : Sub Γ Δ) :=
  (call H W tag L R X Y σ).strT (program f)

theorem term_spec (H W : LFPNumTerm Δ) (tag L R U V : LFPStrTerm Δ) (σ : Sub Γ Δ)
    (η : Context M Δ) (hs : σ.Matches M.toLFPInterp η ρ) :
    (term f H W tag L R U V σ).eval M.toLFPInterp η =
    run f (⟨H.eval M.toLFPInterp η,tag.eval M.toLFPInterp η,L.eval M.toLFPInterp η,
      R.eval M.toLFPInterp η⟩ : Net M) (W.eval M.toLFPInterp η) (U.eval M.toLFPInterp η)
        (V.eval M.toLFPInterp η) ρ := by
  have he := ((((((hs.pushS V).pushS U).pushS R).pushS L).pushS tag).pushN W).pushN H
  rw [term,call,he.evalS]
  exact program_spec f (⟨H.eval M.toLFPInterp η,tag.eval M.toLFPInterp η,
    L.eval M.toLFPInterp η,R.eval M.toLFPInterp η⟩ : Net M) (W.eval M.toLFPInterp η)
      (U.eval M.toLFPInterp η) (V.eval M.toLFPInterp η) ρ

theorem exact_row {i : M.Num} (hi : M.lt i D.H)
    (hf : let T := run f D v X Y ρ
          M.le (M.len (operate f ρ (D.op i) (D.lhs v X T i) (D.rhs v Y T i))) v) :
    let T := run f D v X Y ρ
    Link.row M T v i = operate f ρ (D.op i) (D.lhs v X T i) (D.rhs v Y T i) := by
  dsimp only
  rw [equation f D v X Y ρ hi]
  apply M.str_ext
  intro j
  exact (M.compStr_bit _ _ _ _).trans (and_iff_right_of_imp fun hb => ltLe M (M.l1 _ _ hb) hf)

end Fold

end Internal
end FeasibleLowerBounds
