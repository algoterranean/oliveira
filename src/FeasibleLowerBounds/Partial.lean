module
public import FeasibleLowerBounds.LinkTest
public import FeasibleLowerBounds.Arithmetic

/-! Internal partial sums of bounded numbers. The loop carries a unary total and truncates at b times the step number. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Partial
variable (M : VPVModel.{u})

def ones (n : LFPNumTerm Γ) : LFPStrTerm Γ :=
  .compStr (Δ := [.num]) (.var .here) (.eqNum .zero .zero) (.consNum n .nil)

theorem length_ones (a : LFPNumTerm Γ) (ρ : Context M Γ) :
    M.len ((ones a).eval M.toLFPInterp ρ) = a.eval M.toLFPInterp ρ := by
  apply lenOnes
  intro i
  simp only [ones,LFPStrTerm.eval,M.compStr_bit,OpenFormula.Realize,and_true]
  rfl

def params : Sub Γ (.num :: .str :: .num :: Γ) :=
  Sub.lift (fun v => .there (.there (.there v)))

def liftIndex : Sub (.num :: Γ) (.num :: .str :: .num :: Γ) :=
  Sub.pushN (.var .here) params

variable (f : LFPNumTerm (.num :: Γ))

def loop : Loop (.num :: Γ) where
  init := ones .zero
  step := ones (.add (.len (.svar (.there .here))) (liftIndex.natT f))
  cap := .mul (.var (.there .here)) (.add (.var .here) .one)

def term (b j : LFPNumTerm Δ) (σ : TermEnv Δ Γ) : LFPNumTerm Δ :=
  .len (.limRec (loop f).init (loop f).step (loop f).cap j (.consNum b σ))

variable (ρ : Context M Γ) (b : M.Num)

def val (i : M.Num) := f.eval M.toLFPInterp (ScopedEnv.cons i ρ)
def sum (j : M.Num) := M.len ((loop f).value M (ScopedEnv.cons b ρ) j)

theorem term_spec (c j : LFPNumTerm Δ) (σ : TermEnv Δ Γ) (η : Context M Δ) :
    (term f c j σ).eval M.toLFPInterp η =
      sum M f (σ.eval M.toLFPInterp η) (c.eval M.toLFPInterp η) (j.eval M.toLFPInterp η) := rfl

theorem update (i : M.Num) (y : M.Str) :
    M.len ((loop f).update M (ScopedEnv.cons b ρ) i y) = M.add (M.len y) (val M f ρ i) := by
  have h : (params (Γ := Γ)).Matches M.toLFPInterp
      (ScopedEnv.cons i (ScopedEnv.cons y (ScopedEnv.cons b ρ))) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [loop,Loop.update,length_ones,LFPNumTerm.eval]
  exact congrArg (M.add (M.len y)) ((h.pushN (.var .here)).evalN f)

theorem zero : sum M f ρ b M.zero = M.zero := by
  rw [sum,Loop.base]
  simp only [loop,length_ones,LFPNumTerm.eval]

theorem bounded (j : M.Num) (h : ∀ i, M.lt i j → M.le (val M f ρ i) b) :
    M.le (sum M f ρ b j) (M.mul b j) := by
  let inv : Sigma0BFormula (.num :: .str :: .num :: Γ) :=
    .leNum (.len (.svar (.there .here))) (.mul (.var (.there (.there .here))) (.var .here))
  refine (loop f).verify M inv (ScopedEnv.cons b ρ) j ?_ ?_
  · change M.le (M.len ((ones (Γ := .num :: Γ) .zero).eval M.toLFPInterp (ScopedEnv.cons b ρ))) (M.mul b M.zero)
    rw [length_ones]
    exact M.b9 _
  · intro i hi y ih
    have hl : M.le (M.len ((loop f).update M (ScopedEnv.cons b ρ) i y))
        (M.mul b (M.add i M.one)) := by
      rw [update,M.b6]
      exact addMono M ih (h i hi)
    exact ⟨hl,hl⟩

theorem succ (j : M.Num) (h : ∀ i, M.le (val M f ρ i) b) :
    sum M f ρ b (M.add j M.one) = M.add (sum M f ρ b j) (val M f ρ j) := by
  unfold sum
  rw [Loop.transition,update]
  rw [update]
  change M.le (M.add (sum M f ρ b j) (val M f ρ j)) (M.mul b (M.add j M.one))
  rw [M.b6]
  exact addMono M (bounded M f ρ b j fun i _ => h i) (h j)


theorem upper (j A : M.Num) (h : ∀ i, M.le (val M f ρ i) b)
    (ha : ∀ i, M.lt i j → M.le (val M f ρ i) A) :
    M.le (sum M f ρ b j) (M.mul A j) := by
  let σ : Sub Γ (.num :: .num :: .num :: Γ) :=
    Sub.lift (fun v => .there (.there (.there v)))
  let φ : OpenFormula (.num :: .num :: .num :: Γ) :=
    .leNum (term f (.var (.there .here)) (.var .here) σ.tuple)
      (.mul (.var (.there (.there .here))) (.var .here))
  let η : Context M (.num :: .num :: Γ) := ScopedEnv.cons b (ScopedEnv.cons A ρ)
  have he (i : M.Num) : φ.Realize M.toLFPInterp (ScopedEnv.cons i η) ↔
      M.le (sum M f ρ b i) (M.mul A i) := by
    have hm : σ.Matches M.toLFPInterp (ScopedEnv.cons i η) ρ :=
      ⟨fun _ => rfl,fun _ => rfl⟩
    simp only [φ,OpenFormula.Realize,term_spec,hm.tuple]
    rfl
  apply (he j).mp
  apply upto M φ η
  · rw [he,zero]
    exact M.b9 _
  · intro i hi ih
    rw [he,succ M f ρ b i h,M.b6]
    exact addMono M ((he i).mp ih) (ha i hi)

theorem lower (j : M.Num) (h : ∀ i, M.le (val M f ρ i) b)
    (ha : ∀ i, M.lt i j → val M f ρ i ≠ M.zero) :
    M.le j (sum M f ρ b j) := by
  let σ : Sub Γ (.num :: .num :: Γ) := Sub.lift (fun v => .there (.there v))
  let φ : OpenFormula (.num :: .num :: Γ) :=
    .leNum (.var .here) (term f (.var (.there .here)) (.var .here) σ.tuple)
  let η : Context M (.num :: Γ) := ScopedEnv.cons b ρ
  have he (i : M.Num) : φ.Realize M.toLFPInterp (ScopedEnv.cons i η) ↔
      M.le i (sum M f ρ b i) := by
    have hm : σ.Matches M.toLFPInterp (ScopedEnv.cons i η) ρ :=
      ⟨fun _ => rfl,fun _ => rfl⟩
    simp only [φ,OpenFormula.Realize,term_spec,hm.tuple]
    rfl
  apply (he j).mp
  apply upto M φ η
  · rw [he]
    exact M.b9 _
  · intro i hi ih
    rw [he,succ M f ρ b i h]
    exact addMono M ((he i).mp ih) (one_le M (ha i hi))

end Partial

end Internal
end FeasibleLowerBounds
