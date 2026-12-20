module
public import FeasibleLowerBounds.TermModel

/-! The term structure satisfies the VPV axioms. Validity in every model therefore implies a finite derivation. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Ground
namespace Table
noncomputable section
variable (D : Table Γ)
local notation "I" => D.interp

def rn (x : D.interp.Num) : N Γ := (show D.Num from x).out
def rs (X : D.interp.Str) : S Γ := (show D.Str from X).out
theorem rn_eq (x : D.interp.Num) : (D.rn x).eval I D.vars = x :=
  (D.evalN _).trans (D.n_out _)
theorem rs_eq (x : D.interp.Str) : (D.rs x).eval I D.vars = x :=
  (D.evalS _).trans (D.s_out _)

def model : VPVModel where
  toLFPInterp := D.interp
  b1 x := by
    have h := D.realized (.base (.b1 (D.rn x)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  b2 x y := by
    have h := D.realized (.base (.b2 (D.rn x) (D.rn y)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  b3 x := by
    have h := D.realized (.base (.b3 (D.rn x)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  b4 x y := by
    have h := D.realized (.base (.b4 (D.rn x) (D.rn y)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  b5 x := by
    have h := D.realized (.base (.b5 (D.rn x)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  b6 x y := by
    have h := D.realized (.base (.b6 (D.rn x) (D.rn y)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  b7 x y := by
    have h := D.realized (.base (.b7 (D.rn x) (D.rn y)))
    simp only [OpenFormula.Realize,D.rn_eq] at h
    exact h
  b8 x y := by
    have h := D.realized (.base (.b8 (D.rn x) (D.rn y)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  b9 x := by
    have h := D.realized (.base (.b9 (D.rn x)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  b10 x y := by
    have h := D.realized (.base (.b10 (D.rn x) (D.rn y)))
    simp only [OpenFormula.Realize,D.rn_eq] at h
    exact h
  b11 x y := by
    have h := D.realized (.base (.b11 (D.rn x) (D.rn y)))
    simp only [bi_iff,strict_iff,OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  b12' := by
    have h := D.realized (.base (.pd0))
    simp only [OpenFormula.Realize,LFPNumTerm.eval] at h
    exact h
  b12'' x := by
    have h := D.realized (.base (.pd (D.rn x)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq] at h
    exact h
  l1 X z := by
    have h := D.realized (.base (.l1 (D.rs X) (D.rn z)))
    simp only [strict_iff,OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq,D.rs_eq] at h
    exact h
  l2 X z := by
    have h := D.realized (.base (.l2 (D.rs X) (D.rn z)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq,D.rs_eq] at h
    exact h
  fSE_le X Y := by
    have h := D.realized (.base (.seLe (D.rs X) (D.rs Y)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rs_eq] at h
    exact h
  fSE_diff X Y := by
    have h := D.realized (.base (.diff (D.rs X) (D.rs Y)))
    simp only [bi_iff,strict_iff,OpenFormula.Realize,LFPNumTerm.eval,D.rs_eq] at h
    exact h
  fSE_minimal X Y z := by
    have h := D.realized (.base (.prior (D.rs X) (D.rs Y) (D.rn z)))
    simp only [bi_iff,strict_iff,OpenFormula.Realize,LFPNumTerm.eval,D.rn_eq,D.rs_eq] at h
    exact h
  se' X Y := by
    have h := D.realized (.base (.ext (D.rs X) (D.rs Y)))
    simp only [OpenFormula.Realize,LFPNumTerm.eval,D.rs_eq] at h
    exact h
  compStr_bit t φ ρ z := by
    have h := D.reps_match ρ
    have g := D.realized (.comp (D.reps ρ) t φ (D.rn z))
    rw [bi_iff,OpenFormula.Realize,LFPStrTerm.eval,h.tuple,OpenFormula.Realize,strict_iff,
      h.evalN,L2NumTerm.eval_toLFP,(h.pushN _).realize,D.rn_eq] at g
    exact g
  minNum_le t φ ρ := by
    have h := D.reps_match ρ
    have g := D.realized (.upper (D.reps ρ) t φ)
    rw [OpenFormula.Realize,LFPNumTerm.eval,h.tuple,h.evalN,L2NumTerm.eval_toLFP] at g
    exact g
  minNum_sat t φ ρ := by
    have h := D.reps_match ρ
    have g := D.realized (.witness (D.reps ρ) t φ)
    rw [OpenFormula.Realize,strict_iff,(h.pushN _).realize,LFPNumTerm.eval,h.tuple,h.evalN,
      L2NumTerm.eval_toLFP] at g
    exact g
  minNum_minimal t φ ρ z := by
    have h := D.reps_match ρ
    have g := D.realized (.first (D.reps ρ) t φ (D.rn z))
    rw [OpenFormula.Realize,strict_iff,OpenFormula.Realize,(h.pushN _).realize,
      LFPNumTerm.eval,h.tuple,D.rn_eq] at g
    exact g
  limRec_zero G H t ρ := by
    have h := D.reps_match ρ
    have g := D.realized (.init (D.reps ρ) G H t)
    rw [OpenFormula.Realize,LFPStrTerm.eval,h.tuple,h.evalS] at g
    exact g
  limRec_succ G H t k ρ z := by
    have h := D.reps_match ρ
    have g := D.realized (.step (D.reps ρ) G H t (D.rn k) (D.rn z))
    rw [bi_iff,OpenFormula.Realize,LFPStrTerm.eval,OpenFormula.Realize,strict_iff,
      (h.pushN _).evalN,L2NumTerm.eval_toLFP,OpenFormula.Realize,((h.pushS _).pushN _).evalS,
      LFPStrTerm.eval,h.tuple,LFPNumTerm.eval,D.rn_eq,D.rn_eq] at g
    exact g

end
end Table


theorem complete {p : F Γ}
    (h : ∀ (M : VPVModel.{0}) (ρ : Context M Γ), p.Realize M.toLFPInterp ρ) :
    Provable p := by
  apply compact
  intro v hv
  let D : Table Γ := ⟨v,fun {a} => hv a⟩
  exact (D.truth p).mp (h D.model D.vars)

theorem proof_iff (p : F Γ) :
    Provable p ↔ ∀ (M : VPVModel.{0}) (ρ : Context M Γ), p.Realize M.toLFPInterp ρ :=
  ⟨fun h M ρ => sound M ρ h,complete⟩

end Ground

namespace Inputs

/-- A finite proof from instances of VPV's universal axioms, with nine arbitrary input strings. -/
theorem main_proof {q : ℕ} (hq : 2 ≤ q) : Ground.Provable (main q) :=
  Ground.complete (main_valid hq)

/-- A standard threshold and a finite proof for every fixed gate exponent. -/
theorem powers_proof (ℓ : ℕ) :
    ∃ N : ℕ, Ground.Provable (powers ℓ N) := by
  obtain ⟨N,h⟩ := powers_valid.{0} ℓ
  exact ⟨N,Ground.complete h⟩

end Inputs


end Internal
end FeasibleLowerBounds
