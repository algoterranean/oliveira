module
public import FeasibleLowerBounds.Combine

/-! Bounded strong induction for open predicates and append-only row tables. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

/-- The induction predicate needs an explicit open representation. -/
def Definable (A : M.Num → Prop) :=
  ∃ Γ : List Sort2, ∃ ρ : Context M Γ, ∃ φ : OpenFormula (.num :: Γ),
    ∀ i, φ.Realize M.toLFPInterp (ScopedEnv.cons i ρ) ↔ A i

theorem strong {A : M.Num → Prop} (ha : Definable M A) (n : M.Num)
    (step : ∀ i, M.lt i n → (∀ j, M.lt j i → A j) → A i) :
    ∀ i, M.lt i n → A i := by
  obtain ⟨Γ,ρ,φ,he⟩ := ha
  let ψ : OpenFormula (.num :: Γ) :=
    .not (Matrix.someBelow (.var .here) (skip.propT (.not φ)))
  have iffA (i : M.Num) :
      ψ.Realize M.toLFPInterp (ScopedEnv.cons i ρ) ↔ ∀ j, M.lt j i → A j := by
    have he' (j : M.Num) : (skip.propT (.not φ)).Realize M.toLFPInterp
        (ScopedEnv.cons j (ScopedEnv.cons i ρ)) ↔ ¬ A j := by
      have h : (Sub.lift (fun v => .there (.there v)) : Sub Γ (.num :: .num :: Γ)).Matches
          M.toLFPInterp (ScopedEnv.cons j (ScopedEnv.cons i ρ)) ρ :=
        ⟨fun _ => rfl,fun _ => rfl⟩
      exact ((h.pushN (.var .here)).realize _).trans (he j).not
    unfold ψ
    rw [OpenFormula.Realize,Matrix.someBelow_iff]
    simp only [he',not_exists,not_and,not_not]
    rfl
  apply (iffA n).mp
  apply upto M ψ ρ n
  · exact (iffA _).mpr fun j hj => (ltZero M j hj).elim
  intro i hi ih
  have hp := (iffA i).mp ih
  apply (iffA _).mpr
  intro j hj
  by_cases hh : j = i
  · exact hh.symm ▸ step i hi hp
  exact hp _ ⟨(M.b11 _ _).mpr hj,hh⟩

namespace Append
open Link
abbrev Args := [Sort2.num,.num,.str,.str]
def w0 : LFPNumTerm Args := .var .here
def k0 : LFPNumTerm Args := .var (.there .here)
def spec : Sigma0BFormula (Matrix.Cell Args) :=
  let Γ := Matrix.Cell Args
  let j := LFPNumTerm.var (Γ := Γ) (.there .here)
  let v := LFPNumTerm.var (Γ := Γ) .here
  let w := LFPNumTerm.var (Γ := Γ) (.there (.there .here))
  let k := LFPNumTerm.var (Γ := Γ) (.there (.there (.there .here)))
  let X := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there (.there .here))))
  let Y := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there (.there (.there .here)))))
  .or (.and (.eqNum j k) (.bit Y v))
    (.and (.not (.eqNum j k)) (.bit X (.add (.mul j w) v)))

def term (w k : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) :=
  let σ := Sub.pushN w (Sub.pushN k (Sub.pushS X (Sub.pushS Y Sub.empty)))
  σ.strT (Matrix.term spec w0 (.add k0 .one))

variable (w k : M.Num) (X Y : M.Str)
def data : Context M Args :=
  ScopedEnv.cons w (ScopedEnv.cons k (ScopedEnv.cons X (Count.on M Y)))
def write := Matrix.make M spec (data M w k X Y) w (M.add k M.one)

theorem term_spec (W K : LFPNumTerm Γ) (U V : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term W K U V).eval M.toLFPInterp ρ =
    write M (W.eval M.toLFPInterp ρ) (K.eval M.toLFPInterp ρ)
      (U.eval M.toLFPInterp ρ) (V.eval M.toLFPInterp ρ) := by
  have he := ((((Sub.empty_match M ρ).pushS V).pushS U).pushN K).pushN W
  rw [term,he.evalS,Matrix.term_spec]
  rfl

theorem length : M.le (M.len (write M w k X Y)) (M.mul (M.add k M.one) w) :=
  Matrix.length _ _ _ _ _

theorem entry_iff {j v : M.Num} (hj : M.le j k) (hv : M.lt v w) :
    M.bit (row M (write M w k X Y) w j) v ↔
    (j = k ∧ M.bit Y v) ∨ (j ≠ k ∧ M.bit X (coord M w j v)) := by
  rw [entry,and_iff_right hv]
  exact Matrix.at_cell _ _ _ _ _ ((M.b11 _ _).mp hj) hv

theorem prior {j : M.Num} (hj : M.lt j k) :
    row M (write M w k X Y) w j = row M X w j := by
  apply Compact.row_ext M w (Compact.row_short _ _ _ _) (Compact.row_short _ _ _ _)
  intro v hv
  rw [entry_iff M w k X Y hj.1 hv,entry]
  simp [hj.2,hv]

theorem last : row M (write M w k X Y) w k = Register.get M w Y := by
  apply Compact.row_ext M w (Compact.row_short _ _ _ _) (M.compStr_len_le _ _ _)
  intro v hv
  have he : M.bit (Register.get M w Y) v ↔ M.lt v w ∧ M.bit Y v := M.compStr_bit _ _ _ _
  rw [entry_iff M w k X Y (reflN M k) hv,he]
  simp [hv]

theorem exact_last (hy : M.le (M.len Y) w) : row M (write M w k X Y) w k = Y := by
  apply Compact.row_ext M w (Compact.row_short _ _ _ _) hy
  intro v hv
  rw [entry_iff M w k X Y (reflN M k) hv]
  simp

end Append

end Internal
end FeasibleLowerBounds
