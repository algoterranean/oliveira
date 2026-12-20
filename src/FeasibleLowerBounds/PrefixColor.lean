module
public import FeasibleLowerBounds.Gap

/-! Extend the colored prefix by one vertex and test agreement with a padded color word on a support. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})
namespace Palette

def writeTerm (R v : LFPNumTerm Γ) (Y : LFPStrTerm Γ) (c : LFPNumTerm Γ) :=
  Append.term R v Y (Descent.extendTerm (Partial.ones .zero) R c)

variable (r v : M.Num) (Y : M.Str) (c : M.Num)
def write := Append.write M r v Y (Petal.extend M (Count.empty M) r c)

theorem write_spec (R u : LFPNumTerm Γ) (Z : LFPStrTerm Γ) (a : LFPNumTerm Γ) (ρ : Context M Γ) :
    (writeTerm R u Z a).eval M.toLFPInterp ρ =
      write M (R.eval M.toLFPInterp ρ) (u.eval M.toLFPInterp ρ) (Z.eval M.toLFPInterp ρ)
        (a.eval M.toLFPInterp ρ) := by
  rw [writeTerm,Append.term_spec,Descent.extendTerm_spec]
  rfl

theorem prior {i : M.Num} (hi : M.lt i v) :
    color M r (write M r v Y c) i = color M r Y i := by
  rw [color,write,Append.prior _ _ _ _ _ hi]
  rfl

theorem last (hc : M.lt c r) : color M r (write M r v Y c) v = c := by
  apply exact_color M r _ hc
  intro j hj
  rw [write,Append.entry_iff M _ _ _ _ (reflN M v) hj,Petal.extend_iff]
  simp [hj,Count.empty_bits]

theorem total_write (ht : total M v r Y) (hc : M.lt c r) :
    total M (M.add v M.one) r (write M r v Y c) := by
  intro j hj
  by_cases he : j = v
  · rw [he,last _ _ _ _ _ hc]; exact hc
  have h : M.lt j v := ⟨(M.b11 _ _).mpr hj,he⟩
  rw [prior _ _ _ _ _ h]
  exact ht _ h

end Palette

namespace Pattern
open Palette

def agrees (v R : LFPNumTerm Γ) (q : ℕ) (Y : LFPStrTerm Γ) (e : LFPNumTerm Γ)
    (X : LFPStrTerm Γ) : OpenFormula Γ :=
  let σ : Sub Γ (.num :: Γ) := Sub.lift (fun i => .there i)
  let i := LFPNumTerm.var (Γ := .num :: Γ) .here
  let a := colorTerm (σ.natT R) (σ.strT Y) i
  let b := colorTerm (σ.natT R) (Catalogue.term (σ.natT R) q (σ.natT e)) (Count.term (σ.strT X) i)
  .not (Matrix.someBelow v (.and (.bit (σ.strT X) i) (.not (.eqNum a b))))

theorem agrees_spec (v R : LFPNumTerm Γ) (q : ℕ) (Y : LFPStrTerm Γ) (e : LFPNumTerm Γ)
    (X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (agrees v R q Y e X).Realize M.toLFPInterp ρ ↔
      realizes M (v.eval M.toLFPInterp ρ) (R.eval M.toLFPInterp ρ) q (Y.eval M.toLFPInterp ρ)
        (e.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) := by
  rw [agrees,OpenFormula.Realize,Matrix.someBelow_iff]
  simp only [not_exists,not_and]
  refine forall_congr' fun i => imp_congr Iff.rfl ?_
  have h : (Sub.lift (fun v => .there v) : Sub Γ (.num :: Γ)).Matches M.toLFPInterp
      (ScopedEnv.cons i ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [OpenFormula.Realize,Palette.color_spec,Catalogue.term_spec,Count.term_spec,
    h.evalN,h.evalS,not_and,not_not]
  rfl

variable (v r : M.Num) (q : ℕ) (Y : M.Str) (e : M.Num) (X : M.Str)
theorem write_iff {c : M.Num} (hc : M.lt c r) :
    realizes M (M.add v M.one) r q (write M r v Y c) e X ↔
      realizes M v r q Y e X ∧ (M.bit X v → c = digit M r q e (Count.total M X v)) := by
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

end Pattern

end Internal
end FeasibleLowerBounds
