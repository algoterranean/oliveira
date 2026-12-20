module
public import FeasibleLowerBounds.Ranks

/-! Internal construction of a row-major matrix from a bounded cell formula. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Matrix
variable (M : VPVModel.{u})

abbrev Cell (Γ : List Sort2) := Sort2.num :: .num :: Γ
abbrev ContextOf (Γ : List Sort2) := Sort2.num :: .num :: .num :: Γ

def base : Sub Γ (Cell (ContextOf Γ)) :=
  Sub.lift (fun v => .there (.there (.there (.there (.there v)))))

def coords : Sub (Cell Γ) (Cell (ContextOf Γ)) :=
  Sub.pushN (.var .here) (Sub.pushN (.var (.there .here)) base)

def inner (φ : Sigma0BFormula (Cell Γ)) : OpenFormula (Cell (ContextOf Γ)) :=
  let v := LFPNumTerm.var (Γ := Cell (ContextOf Γ)) .here
  let i := LFPNumTerm.var (Γ := Cell (ContextOf Γ)) (.there .here)
  let k := LFPNumTerm.var (Γ := Cell (ContextOf Γ)) (.there (.there .here))
  let w := LFPNumTerm.var (Γ := Cell (ContextOf Γ)) (.there (.there (.there .here)))
  .and (.eqNum (.add (.mul i w) v) k) (coords.propT φ.toOpen)

def someBelow (t : LFPNumTerm Γ) (φ : OpenFormula (.num :: Γ)) : OpenFormula Γ :=
  let a := LFPNumTerm.minNum (.var .here) (skip.propT φ)
    (.consNum t (Sub.lift (fun i => i)).tuple)
  .and (.leNum a t) (.not (.eqNum a t))

theorem someBelow_iff (t : LFPNumTerm Γ) (φ : OpenFormula (.num :: Γ)) (ρ : Context M Γ) :
    (someBelow t φ).Realize M.toLFPInterp ρ ↔ ∃ i, M.lt i (t.eval M.toLFPInterp ρ) ∧
      φ.Realize M.toLFPInterp (ScopedEnv.cons i ρ) := by
  let n := t.eval M.toLFPInterp ρ
  let η : Context M (.num :: Γ) := ScopedEnv.cons n ρ
  have hid : (Sub.lift (fun v => v)).Matches M.toLFPInterp ρ ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  have he (i : M.Num) :
      (skip.propT φ).Realize M.toLFPInterp (ScopedEnv.cons i η) ↔
        φ.Realize M.toLFPInterp (ScopedEnv.cons i ρ) := by
    have hh : (Sub.lift (fun v => .there (.there v)) : Sub Γ (.num :: .num :: Γ)).Matches
        M.toLFPInterp (ScopedEnv.cons i η) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
    exact (hh.pushN (.var .here)).realize φ
  simp only [someBelow,OpenFormula.Realize,LFPNumTerm.eval,TermEnv.eval,hid.tuple]
  let a := M.minNumVal (.var .here) (skip.propT φ) η
  change M.lt a n ↔ _
  constructor
  · exact fun h => ⟨a,h,(he a).mp (M.minNum_sat (.var .here) (skip.propT φ) η h)⟩
  · rintro ⟨i,hi,hφ⟩
    refine ⟨M.minNum_le (.var .here) (skip.propT φ) η,fun heq => ?_⟩
    have hl : M.lt i a := by rw [heq]; exact hi
    exact M.minNum_minimal (.var .here) (skip.propT φ) η i hl ((he _).mpr hφ)

def code (φ : Sigma0BFormula (Cell Γ)) : OpenFormula (ContextOf Γ) :=
  someBelow (.var (.there (.there .here)))
    (someBelow (.var (.there (.there .here))) (inner φ))

def cap : L2NumTerm (Cell Γ) := .mul (.var (.there .here)) (.var .here)
def term (φ : Sigma0BFormula (Cell Γ)) (w h : LFPNumTerm Γ) :=
  LFPStrTerm.compStr cap (code φ)
    (.consNum w (.consNum h (Sub.lift (fun v => v)).tuple))

variable (φ : Sigma0BFormula (Cell Γ)) (ρ : Context M Γ) (w h : M.Num)

def data : Context M (Cell Γ) := ScopedEnv.cons w (ScopedEnv.cons h ρ)

def make := M.compStrVal cap (code φ) (data M ρ w h)

theorem term_spec (a b : LFPNumTerm Γ) :
    (term φ a b).eval M.toLFPInterp ρ =
      make M φ ρ (a.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ) := by
  have hid : (Sub.lift (fun v => v)).Matches M.toLFPInterp ρ ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [term,LFPStrTerm.eval,TermEnv.eval,hid.tuple]
  rfl

theorem length : M.le (M.len (make M φ ρ w h)) (M.mul h w) := M.compStr_len_le _ _ _


theorem inner_spec (k i v : M.Num) :
    (inner φ).Realize M.toLFPInterp
        (ScopedEnv.cons v (ScopedEnv.cons i (ScopedEnv.cons k (data M ρ w h)))) ↔
      Link.coord M w i v = k ∧
        φ.Realize M.toLFPInterp (ScopedEnv.cons v (ScopedEnv.cons i ρ)) := by
  have hh : base.Matches M.toLFPInterp
      (ScopedEnv.cons v (ScopedEnv.cons i (ScopedEnv.cons k (data M ρ w h)))) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  exact and_congr Iff.rfl
    ((((hh.pushN (.var (.there .here))).pushN (.var .here)).realize φ.toOpen).trans
      (M.realize_toOpen φ _))

theorem at_cell {i v : M.Num} (hi : M.lt i h) (hv : M.lt v w) :
    M.bit (make M φ ρ w h) (Link.coord M w i v) ↔
      φ.Realize M.toLFPInterp (ScopedEnv.cons v (ScopedEnv.cons i ρ)) := by
  simp only [make,M.compStr_bit,code,someBelow_iff,inner_spec]
  constructor
  · rintro ⟨_,a,_,b,hb,he,hφ⟩
    obtain ⟨rfl,rfl⟩ := coord_inj M hb hv he
    exact hφ
  · intro hφ
    have hlt := coord_lt M M.zero hi hv
    change M.lt _ (M.add (M.mul h w) M.zero) at hlt
    rw [M.b3] at hlt
    exact ⟨hlt,i,hi,v,hv,rfl,hφ⟩

end Matrix

end Internal
end FeasibleLowerBounds
