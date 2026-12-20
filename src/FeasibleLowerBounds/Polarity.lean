module
public import FeasibleLowerBounds.BlockProof

/-! A signed request specifies a target bit at each position of its support. The target can vary with the alternative. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Polarity
open Palette

open Classical in
noncomputable def want (H : M.Str) (v : M.Num) : M.Num :=
  if M.bit H v then M.one else M.zero

theorem want_lt (H : M.Str) (v : M.Num) : M.lt (want M H v) (num M 2) := by
  have h : M.lt M.one (num M 2) := by
    change M.lt M.one (M.add (num M 1) M.one)
    rw [Small.one]
    exact succN M _
  rw [want]
  split
  · exact h
  exact ltLe M (Signal.zero_lt M) h.1

local notation "E" => M.toLFPInterp
theorem want_spec (H : LFPStrTerm Γ) (i : LFPNumTerm Γ) (ρ : Context M Γ) :
    (Sparse.gated H i .one).eval E ρ = want M (H.eval E ρ) (i.eval E ρ) := by
  rw [want]
  split
  · exact Sparse.gated_hit M _ _ .one _ ‹_›
  · exact Sparse.gated_miss M _ _ .one _ ‹_›

def realizes (v r : M.Num) (Y H X : M.Str) :=
  ∀ i, M.lt i v → M.bit X i → color M r Y i = want M H i

def agrees (v R : LFPNumTerm Γ) (Y : LFPStrTerm Γ) (H : LFPStrTerm Γ)
    (X : LFPStrTerm Γ) : OpenFormula Γ :=
  let σ : Sub Γ (.num :: Γ) := Sub.lift (fun i => .there i)
  let i := LFPNumTerm.var (Γ := .num :: Γ) .here
  let a := colorTerm (σ.natT R) (σ.strT Y) i
  let b := Sparse.gated (σ.strT H) i .one
  .not (Matrix.someBelow v (.and (.bit (σ.strT X) i) (.not (.eqNum a b))))

theorem agrees_spec (v R : LFPNumTerm Γ) (Y : LFPStrTerm Γ) (H : LFPStrTerm Γ)
    (X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (agrees v R Y H X).Realize M.toLFPInterp ρ ↔
      realizes M (v.eval M.toLFPInterp ρ) (R.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ)
        (H.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) := by
  rw [agrees,OpenFormula.Realize,Matrix.someBelow_iff]
  simp only [not_exists,not_and]
  refine forall_congr' fun i => imp_congr Iff.rfl ?_
  have h : (Sub.lift (fun v => .there v) : Sub Γ (.num :: Γ)).Matches M.toLFPInterp
      (ScopedEnv.cons i ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [OpenFormula.Realize,Palette.color_spec,want_spec M,
    h.evalN,h.evalS,not_and,not_not]
  rfl

variable (v r : M.Num) (Y : M.Str) (H : M.Str) (X : M.Str)
theorem write_iff {c : M.Num} (hc : M.lt c r) :
    realizes M (M.add v M.one) r (write M r v Y c) H X ↔
      realizes M v r Y H X ∧ (M.bit X v → c = want M H v) := by
  constructor
  · intro h
    constructor
    · intro i hi hx
      exact (Palette.prior M r v Y c hi).symm.trans (h _ (ltLe M hi (succN M _).1) hx)
    exact fun hx => (last M r v Y c hc).symm.trans (h _ (succN M _) hx)
  rintro ⟨ha,hb⟩ i hi hx
  by_cases he : i = v
  · subst i
    exact (last M r v Y c hc).trans (hb hx)
  have hh : M.lt i v := ⟨(M.b11 _ _).mpr hi,he⟩
  exact (Palette.prior M r v Y c hh).trans (ha i hh hx)

end Polarity


end FeasibleLowerBounds.Internal.Restriction
