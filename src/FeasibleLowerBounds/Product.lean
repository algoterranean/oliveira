module
public import FeasibleLowerBounds.Track

/-! Truncated internal products and an exactness criterion for variable exponents. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

theorem mulMonoBoth {a b c d : M.Num} (h : M.le a b) (k : M.le c d) :
    M.le (M.mul a c) (M.mul b d) := M.le_trans (mulMonoR M h _) (mulMonoL M _ k)

namespace Partial
theorem track (f : LFPNumTerm (.num :: Γ)) (ρ : Context M Γ) (b : M.Num) :
    Track M (sum M f ρ b) := by
  let σ : Sub Γ (.num :: .num :: Γ) := Sub.lift (fun v => .there (.there v))
  refine ⟨.num :: Γ,ScopedEnv.cons b ρ,term f (.var (.there .here)) (.var .here) σ.tuple,fun i => ?_⟩
  have h : σ.Matches M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons b ρ)) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  rw [term_spec,h.tuple]
  rfl
end Partial

namespace Product
open Partial
variable (f : LFPNumTerm (.num :: Γ))

def loop : Loop (.num :: Γ) where
  init := ones .one
  step := ones (.mul (.len (.svar (.there .here))) (liftIndex.natT f))
  cap := .var (.there .here)

def term (b j : LFPNumTerm Δ) (σ : TermEnv Δ Γ) : LFPNumTerm Δ :=
  .len (.limRec (loop f).init (loop f).step (loop f).cap j (.consNum b σ))

variable (ρ : Context M Γ) (b : M.Num)

def value (j : M.Num) := M.len ((loop f).value M (ScopedEnv.cons b ρ) j)

theorem term_spec (c j : LFPNumTerm Δ) (σ : TermEnv Δ Γ) (η : Context M Δ) :
    (term f c j σ).eval M.toLFPInterp η =
      value M f (σ.eval M.toLFPInterp η) (c.eval M.toLFPInterp η) (j.eval M.toLFPInterp η) := rfl

theorem update (i : M.Num) (y : M.Str) :
    M.len ((loop f).update M (ScopedEnv.cons b ρ) i y) = M.mul (M.len y) (val M f ρ i) := by
  have h : (params (Γ := Γ)).Matches M.toLFPInterp
      (ScopedEnv.cons i (ScopedEnv.cons y (ScopedEnv.cons b ρ))) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [loop,Loop.update,length_ones,LFPNumTerm.eval]
  exact congrArg (M.mul (M.len y)) ((h.pushN (.var .here)).evalN f)

theorem zero : value M f ρ b M.zero = M.one := by
  rw [value,Loop.base]
  simp only [loop,length_ones,LFPNumTerm.eval]


theorem track : Track M (value M f ρ b) := by
  let σ : Sub Γ (.num :: .num :: Γ) := Sub.lift (fun v => .there (.there v))
  refine ⟨.num :: Γ,ScopedEnv.cons b ρ,term f (.var (.there .here)) (.var .here) σ.tuple,fun i => ?_⟩
  have h : σ.Matches M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons b ρ)) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  rw [term_spec,h.tuple]
  rfl

theorem bounded (hb : M.le M.one b) (n : M.Num) : M.le (value M f ρ b n) b := by
  by_cases hz : n = M.zero
  · rw [hz,zero]; exact hb
  rw [← M.b12'' _ hz]
  apply leFromBits
  intro j hj
  exact ((M.limRec_succ (loop f).init (loop f).step (loop f).cap (M.pd n)
    (ScopedEnv.cons b ρ) j).mp hj).1

theorem succ (i : M.Num) (h : M.le (M.mul (value M f ρ b i) (val M f ρ i)) b) :
    value M f ρ b (M.add i M.one) = M.mul (value M f ρ b i) (val M f ρ i) := by
  unfold value
  rw [Loop.transition,update]
  rw [update]
  exact h

def base : LFPNumTerm [.num,.num] := .var (.there .here)
def powerTerm (B Q n : LFPNumTerm Δ) := term base B n (.consNum Q .nil)
def power (Q : M.Num) := value M base (num1 M Q) b

theorem power_spec (B Q n : LFPNumTerm Δ) (η : Context M Δ) :
    (powerTerm B Q n).eval M.toLFPInterp η =
      power M (B.eval M.toLFPInterp η) (Q.eval M.toLFPInterp η) (n.eval M.toLFPInterp η) := rfl

structure Fits (Q n : M.Num) : Prop where
  start : M.le M.one b
  fits : ∀ i, M.lt i n → M.le (M.mul (power M b Q i) Q) b

variable {M b} {Q n : M.Num}
theorem Fits.step (h : Fits M b Q n) {i : M.Num} (hi : M.lt i n) :
    power M b Q (M.add i M.one) = M.mul (power M b Q i) Q :=
  succ M base _ _ _ (h.fits i hi)

theorem power_zero : power M b Q M.zero = M.one := zero _ _ _ _
theorem power_track : Track M (power M b Q) := track _ _ _ _


theorem Fits.restrict (h : Fits M b Q n) {k : M.Num} (hk : M.le k n) :
    Fits M b Q k := ⟨h.start,fun i hi => h.fits i (ltLe M hi hk)⟩

theorem Fits.dominates (h : Fits M b Q n)
    (f : LFPNumTerm (.num :: Γ)) (ρ : Context M Γ)
    (hf : ∀ i, M.lt i n → M.le (val M f ρ i) Q) :
    ∀ i, M.le i n → M.le (value M f ρ b i) (power M b Q i) := by
  have ha := (track M f ρ b).le (power_track (Q := Q) (b := b))
  apply Definable.upto M ha n
  · rw [zero,power_zero]; exact reflN _ _
  intro i hi ih
  have hl := mulMonoBoth M ih (hf i hi)
  rw [succ _ _ _ _ i (M.le_trans hl (h.fits _ hi)),h.step hi]
  exact hl

theorem Fits.smaller (h : Fits M b Q n) {q : M.Num} (hq : M.le q Q) :
    Fits M b q n := by
  refine ⟨h.start,fun i hi => ?_⟩
  have he := h.dominates base (num1 M q) (fun _ _ => hq) i hi.1
  exact M.le_trans (mulMonoBoth M he hq) (h.fits _ hi)

theorem Fits.exact (h : Fits M b Q n)
    (f : LFPNumTerm (.num :: Γ)) (ρ : Context M Γ)
    (hf : ∀ i, M.lt i n → M.le (val M f ρ i) Q) {i : M.Num} (hi : M.lt i n) :
    value M f ρ b (M.add i M.one) = M.mul (value M f ρ b i) (val M f ρ i) :=
  succ _ _ _ _ _ (M.le_trans (mulMonoBoth M (h.dominates f ρ hf i hi.1) (hf i hi))
    (h.fits _ hi))

theorem Fits.constant (h : Fits M b Q n)
    (f : LFPNumTerm (.num :: Γ)) (ρ : Context M Γ)
    (hf : ∀ i, M.lt i n → val M f ρ i = Q) :
    value M f ρ b n = power M b Q n := by
  have ha := (track M f ρ b).eq (power_track (Q := Q) (b := b))
  refine Definable.upto M ha n ?_ ?_ n (reflN M _)
  · rw [zero,power_zero]
  intro i hi ih
  rw [h.exact f ρ (fun j hj => (hf j hj).symm ▸ reflN M Q) hi,h.step hi,ih,hf _ hi]

theorem Fits.congr (h : Fits M b Q n)
    (f : LFPNumTerm (.num :: Γ)) (g : LFPNumTerm (.num :: Δ)) (ρ : Context M Γ) (η : Context M Δ)
    (hf : ∀ i, M.lt i n → M.le (val M f ρ i) Q)
    (he : ∀ i, M.lt i n → val M f ρ i = val M g η i) :
    value M f ρ b n = value M g η b n := by
  have hg : ∀ i, M.lt i n → M.le (val M g η i) Q := by
    intro i hi
    rw [← he i hi]
    exact hf i hi
  have ha := (track M f ρ b).eq (track M g η b)
  refine Definable.upto M ha n ?_ ?_ n (reflN M _)
  · rw [zero,zero]
  intro i hi ih
  rw [h.exact f ρ hf hi,h.exact g η hg hi,ih,he _ hi]


end Product

end Internal
end FeasibleLowerBounds
