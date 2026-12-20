module
public import FeasibleLowerBounds.SignedChildren

/-! A shared array of wires with signed edges and a per-wire output sign. One synchronous step represents unbounded OR, AND by De Morgan, or unary negation. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

structure Network (Γ : List Sort2) where
  width : LFPNumTerm Γ
  wires : LFPNumTerm Γ
  edge : LFPStrTerm Γ
  negIn : LFPStrTerm Γ
  negOut : LFPStrTerm Γ

namespace Network
open Weighted.Data (shift shift_matches)
open Link

def toggle (p v : Prop) := ¬(p ↔ v)
def xorTest (p v : OpenFormula Γ) := OpenFormula.not (Flip.eqv p v)

theorem toggle_congr {p v u : Prop} (h : v ↔ u) : toggle p v ↔ toggle p u :=
  not_congr (iff_congr Iff.rfl h)

theorem xor_iff (p v : OpenFormula Γ) (ρ : Context M Γ) :
    (xorTest p v).Realize M.toLFPInterp ρ ↔
      toggle (p.Realize M.toLFPInterp ρ) (v.Realize M.toLFPInterp ρ) :=
  not_congr (Flip.eqv_iff M _ _ _)

variable (D : Network Γ) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => D.width.eval E ρ
local notation "s" => D.wires.eval E ρ

def accept (i j : M.Num) (v : Prop) :=
  M.bit (D.edge.eval E ρ) (coord M s i j) ∧
  toggle (M.bit (D.negIn.eval E ρ) (coord M s i j)) v

def run : ℕ → M.Num → M.Str → Prop
  | 0, i, Z => (M.lt i w ∧ M.bit Z i) ∨ i = M.add w M.one
  | d+1, i, Z => toggle (M.bit (D.negOut.eval E ρ) i)
      (∃ j, M.lt j s ∧ D.accept M ρ i j (run d j Z))

def acceptTest {Δ} (σ : Sub Γ Δ) (i j : LFPNumTerm Δ) (v : OpenFormula Δ) :=
  let a := LFPNumTerm.add (.mul i (σ.natT D.wires)) j
  OpenFormula.and (.bit (σ.strT D.edge) a) (xorTest (.bit (σ.strT D.negIn) a) v)

def compile : ℕ → {Δ : List Sort2} → Sub Γ Δ → LFPNumTerm Δ → LFPStrTerm Δ → OpenFormula Δ
  | 0, _, σ, i, Z =>
    .or (.and (.leNum (.add i .one) (σ.natT D.width)) (.bit Z i))
      (.eqNum i (.add (σ.natT D.width) .one))
  | d+1, _, σ, i, Z =>
    xorTest (.bit (σ.strT D.negOut) i) (Matrix.someBelow (σ.natT D.wires)
      (D.acceptTest (σ.after shift) (shift.natT i) (.var .here)
        (compile d (σ.after shift) (.var .here) (shift.strT Z))))

variable {Δ : List Sort2} {σ : Sub Γ Δ} {η : Context M Δ}

theorem accept_iff (h : σ.Matches E η ρ) (i j : LFPNumTerm Δ) (v : OpenFormula Δ) :
    (D.acceptTest σ i j v).Realize E η ↔
      D.accept M ρ (i.eval E η) (j.eval E η) (v.Realize E η) := by
  simp only [acceptTest,OpenFormula.Realize,LFPNumTerm.eval,h.evalN,h.evalS,xor_iff]
  rfl

theorem compile_iff (d : ℕ) (h : σ.Matches E η ρ) (i : LFPNumTerm Δ) (Z : LFPStrTerm Δ) :
    (D.compile d σ i Z).Realize E η ↔ D.run M ρ d (i.eval E η) (Z.eval E η) := by
  induction d generalizing Δ with
  | zero =>
    simp only [compile,OpenFormula.Realize,LFPNumTerm.eval,h.evalN,succ_le,run]
  | succ d ih =>
    rw [compile,xor_iff,OpenFormula.Realize,h.evalS,Matrix.someBelow_iff,h.evalN,run]
    apply toggle_congr
    apply exists_congr
    intro j
    refine and_congr_right fun _ => ?_
    have a := shift_matches M η j
    have b := h.after M a
    rw [accept_iff M D ρ b,ih b,a.evalN,a.evalS]
    rfl

end Network


end FeasibleLowerBounds.Internal.Restriction
