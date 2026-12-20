module
public import FeasibleLowerBounds.Positive

/-! Select the first eligible occurrence of each candidate. All searches are bounded VPV number minimizations. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Mark
variable (M : VPVModel.{u})

def term (n : LFPNumTerm Γ) (φ : OpenFormula (.num :: Γ)) :=
  LFPStrTerm.compStr (.var .here) (skip.propT φ)
    (.consNum n (Sub.lift (fun v => v)).tuple)

def flags (φ : OpenFormula (.num :: Γ)) (ρ : Context M Γ) (n : M.Num) :=
  M.compStrVal (.var .here) (skip.propT φ) (ScopedEnv.cons n ρ)

theorem spec (n : LFPNumTerm Γ) (φ : OpenFormula (.num :: Γ)) (ρ : Context M Γ) :
    (term n φ).eval M.toLFPInterp ρ = flags M φ ρ (n.eval M.toLFPInterp ρ) := by
  have h : (Sub.lift (fun v => v)).Matches M.toLFPInterp ρ ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [term,LFPStrTerm.eval,TermEnv.eval,h.tuple]
  rfl

theorem bit (φ : OpenFormula (.num :: Γ)) (ρ : Context M Γ) (n i : M.Num) :
    M.bit (flags M φ ρ n) i ↔ M.lt i n ∧ φ.Realize M.toLFPInterp (ScopedEnv.cons i ρ) := by
  rw [flags,M.compStr_bit]
  have h : (Sub.lift (fun v => .there (.there v)) : Sub Γ (.num :: .num :: Γ)).Matches
      M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons n ρ)) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  exact and_congr Iff.rfl ((h.pushN (.var .here)).realize φ)

end Mark

structure Candidates (Γ : List Sort2) where
  width : LFPNumTerm Γ
  cap : LFPNumTerm Γ
  value : LFPStrTerm (.num :: Γ)
  take : OpenFormula (.num :: Γ)

namespace Candidates

variable (c : Candidates Γ)
def same : OpenFormula (.num :: .num :: Γ) :=
  .and (skip.propT c.take) (.eqStr (skip.strT c.value)
    ((Sub.lift (fun v => .there v)).strT c.value))

def first : OpenFormula (.num :: Γ) :=
  .and c.take (.not (Matrix.someBelow (.var .here) c.same))

def marks := Mark.term c.cap c.first
def height := Count.term c.marks c.cap

variable (M : VPVModel.{u}) (ρ : Context M Γ)
def n := c.cap.eval M.toLFPInterp ρ
def w := c.width.eval M.toLFPInterp ρ
def atPos (i : M.Num) := c.value.eval M.toLFPInterp (ScopedEnv.cons i ρ)
def ok (i : M.Num) := c.take.Realize M.toLFPInterp (ScopedEnv.cons i ρ)
def selected := c.marks.eval M.toLFPInterp ρ
def h := c.height.eval M.toLFPInterp ρ

theorem same_iff (i j : M.Num) :
    c.same.Realize M.toLFPInterp (ScopedEnv.cons j (ScopedEnv.cons i ρ)) ↔
    c.ok M ρ j ∧ c.atPos M ρ j = c.atPos M ρ i := by
  have h₁ : (Sub.lift (fun v => .there (.there v)) : Sub Γ (.num :: .num :: Γ)).Matches
      M.toLFPInterp (ScopedEnv.cons j (ScopedEnv.cons i ρ)) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  have h₂ : (Sub.lift (fun v => .there v) : Sub (.num :: Γ) (.num :: .num :: Γ)).Matches
      M.toLFPInterp (ScopedEnv.cons j (ScopedEnv.cons i ρ)) (ScopedEnv.cons i ρ) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  have h₃ : skip.Matches M.toLFPInterp (ScopedEnv.cons j (ScopedEnv.cons i ρ))
      (ScopedEnv.cons j ρ) := h₁.pushN (.var .here)
  simp only [same,OpenFormula.Realize,h₃.realize,h₃.evalS,h₂.evalS]
  rfl

theorem bit (i : M.Num) :
    M.bit (c.selected M ρ) i ↔ M.lt i (c.n M ρ) ∧ c.ok M ρ i ∧
      ¬ ∃ j, M.lt j i ∧ c.ok M ρ j ∧ c.atPos M ρ j = c.atPos M ρ i := by
  rw [selected,marks,Mark.spec,Mark.bit,first]
  simp only [OpenFormula.Realize,Matrix.someBelow_iff,same_iff]
  rfl

theorem representative {i : M.Num} (hi : M.lt i (c.n M ρ)) (hx : c.ok M ρ i) :
    ∃ j, M.bit (c.selected M ρ) j ∧ c.atPos M ρ j = c.atPos M ρ i := by
  let F := Mark.flags M c.same (ScopedEnv.cons i ρ) (c.n M ρ)
  have he (j : M.Num) : M.bit F j ↔ M.lt j (c.n M ρ) ∧ c.ok M ρ j ∧
      c.atPos M ρ j = c.atPos M ρ i :=
    (Mark.bit _ _ _ _ _).trans (and_congr Iff.rfl (c.same_iff M ρ i j))
  obtain ⟨_,hh,hb⟩ := Count.witness M (Count.positive_of_hit M hi ((he i).mpr ⟨hi,hx,rfl⟩))
  obtain ⟨hj,hx',eq⟩ := (he _).mp hh
  refine ⟨_,(c.bit M ρ _).mpr ⟨hj,hx',?_⟩,eq⟩
  rintro ⟨x,hxx,hv,heq⟩
  exact hb _ hxx ((he x).mpr ⟨ltLe M hxx hj.1,hv,heq.trans eq⟩)

theorem unique {i j : M.Num} (hi : M.bit (c.selected M ρ) i) (hj : M.bit (c.selected M ρ) j)
    (he : c.atPos M ρ i = c.atPos M ρ j) : i = j := by
  obtain ⟨_,hx,hn⟩ := (c.bit M ρ i).mp hi
  obtain ⟨_,hy,hm⟩ := (c.bit M ρ j).mp hj
  by_contra h
  rcases M.b10 i j with hl|hl
  · exact hm ⟨i,⟨hl,h⟩,hx,he⟩
  · exact hn ⟨j,⟨hl,Ne.symm h⟩,hy,he.symm⟩

end Candidates

end Internal
end FeasibleLowerBounds
