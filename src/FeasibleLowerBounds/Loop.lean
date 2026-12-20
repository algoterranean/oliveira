module
public import FeasibleLowerBounds.Substitution

/-! Section 6. Induction with an explicit state term in every model of two-sorted VPV. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


abbrev Context (M : VPVModel.{u}) (Γ : List Sort2) := Env M.Num M.Str Γ
variable (M : VPVModel.{u})

theorem reflN (x : M.Num) : M.le x x := (M.b10 x x).elim id id

theorem succN (x : M.Num) : M.lt x (M.add x M.one) := (M.b11 x x).mp (reflN M x)

theorem ltLe {x y z : M.Num} (h : M.lt x y) (g : M.le y z) : M.lt x z :=
  ⟨M.le_trans h.1 g,fun e => h.2 (M.b7 x y h.1 (e ▸ g))⟩

theorem leLt {x y z : M.Num} (h : M.le x y) (g : M.lt y z) : M.lt x z :=
  ⟨M.le_trans h g.1,fun e => g.2 (M.b7 y z g.1 (e ▸ h))⟩

theorem succ_le {x y : M.Num} : M.le (M.add x M.one) y ↔ M.lt x y := by
  refine ⟨ltLe M (succN M x),fun h => ?_⟩
  rcases M.b10 (M.add x M.one) y with he|he
  · exact he
  · by_cases ha : y = M.add x M.one
    · exact ha ▸ reflN _ _
    · exact (h.2 (M.b7 _ _ h.1 ((M.b11 _ _).mpr ⟨he,ha⟩))).elim

def skip : Sub (.num :: Γ) (.num :: .num :: Γ) :=
  Sub.pushN (.var .here) (Sub.lift (fun v => .there (.there v)))

theorem upto (φ : OpenFormula (.num :: Γ)) (ρ : Context M Γ) (n : M.Num)
    (hb : φ.Realize M.toLFPInterp (ScopedEnv.cons M.zero ρ))
    (hs : ∀ x, M.lt x n → φ.Realize M.toLFPInterp (ScopedEnv.cons x ρ) →
      φ.Realize M.toLFPInterp (ScopedEnv.cons (M.add x M.one) ρ)) :
    φ.Realize M.toLFPInterp (ScopedEnv.cons n ρ) := by
  let ψ : OpenFormula (.num :: .num :: Γ) :=
    .imp (.leNum (.var .here) (.var (.there .here))) (skip.propT φ)
  have eqn (x : M.Num) :
      ψ.Realize M.toLFPInterp (ScopedEnv.cons x (ScopedEnv.cons n ρ)) ↔
        (M.le x n → φ.Realize M.toLFPInterp (ScopedEnv.cons x ρ)) := by
    have hh : (Sub.lift (fun v => .there (.there v)) : Sub Γ (.num :: .num :: Γ)).Matches M.toLFPInterp
        (ScopedEnv.cons x (ScopedEnv.cons n ρ)) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
    exact imp_congr Iff.rfl ((hh.pushN (.var .here)).realize φ)
  refine (eqn n).mp (M.open_ind ψ (ScopedEnv.cons n ρ)
    ((eqn _).mpr fun _ => hb) ?_ n) (reflN _ _)
  intro x ih
  apply (eqn _).mpr
  intro hx
  have hlt := (succ_le M).mp hx
  exact hs x hlt ((eqn _).mp ih hlt.1)

structure Loop (Γ : List Sort2) where
  init : LFPStrTerm Γ
  step : LFPStrTerm (.num :: .str :: Γ)
  cap : L2NumTerm (.num :: Γ)

namespace Loop
variable (p : Loop Γ)

def state (i : LFPNumTerm Δ) (args : Sub Γ Δ) :=
  LFPStrTerm.limRec p.init p.step p.cap i args.tuple

def value (ρ : Context M Γ) (i : M.Num) := M.limRecVal p.init p.step p.cap i ρ

def update (ρ : Context M Γ) (i : M.Num) (y : M.Str) :=
  p.step.eval M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons y ρ))

def width (ρ : Context M Γ) (i : M.Num) :=
  p.cap.eval M.toLFPInterp (ScopedEnv.cons i ρ)

theorem base (ρ : Context M Γ) : p.value M ρ M.zero = p.init.eval M.toLFPInterp ρ :=
  M.limRec_zero _ _ _ _

theorem transition (ρ : Context M Γ) (i : M.Num)
    (h : M.le (M.len (p.update M ρ i (p.value M ρ i))) (p.width M ρ i)) :
    p.value M ρ (M.add i M.one) = p.update M ρ i (p.value M ρ i) := by
  apply M.str_ext
  intro j
  exact (M.limRec_succ _ _ _ i ρ j).trans
    ⟨And.right,fun hh => ⟨ltLe M (M.l1 _ _ hh) h,hh⟩⟩

def invariant (φ : Sigma0BFormula (.num :: .str :: Γ)) : OpenFormula (.num :: Γ) :=
  let env : Sub Γ (.num :: Γ) := Sub.lift (fun i => .there i)
  (Sub.pushN (.var .here) (Sub.pushS (p.state (.var .here) env) env)).propT φ.toOpen

def holds (φ : Sigma0BFormula (.num :: .str :: Γ)) (ρ : Context M Γ)
    (i : M.Num) (y : M.Str) :=
  φ.Realize M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons y ρ))

theorem invariant_iff (φ : Sigma0BFormula (.num :: .str :: Γ))
    (ρ : Context M Γ) (i : M.Num) :
    (p.invariant φ).Realize M.toLFPInterp (ScopedEnv.cons i ρ) ↔
      holds M φ ρ i (p.value M ρ i) := by
  let env : Sub Γ (.num :: Γ) := Sub.lift (fun i => .there i)
  have hm : env.Matches M.toLFPInterp (ScopedEnv.cons i ρ) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  have h := ((hm.pushS (p.state (.var .here) env)).pushN (.var .here)).realize φ.toOpen
  rw [M.realize_toOpen,state,LFPStrTerm.eval,hm.tuple] at h
  exact h


/-- The invariant is bounded syntax. Only the reachable states need fit.
The proof uses the open formula obtained after substitution and elimination. -/
theorem verify (φ : Sigma0BFormula (.num :: .str :: Γ)) (ρ : Context M Γ) (n : M.Num)
    (hb : holds M φ ρ M.zero (p.init.eval M.toLFPInterp ρ))
    (hs : ∀ i, M.lt i n → ∀ y, holds M φ ρ i y →
      M.le (M.len (p.update M ρ i y)) (p.width M ρ i) ∧
      holds M φ ρ (M.add i M.one) (p.update M ρ i y)) :
    holds M φ ρ n (p.value M ρ n) := by
  apply (p.invariant_iff M φ ρ n).mp
  apply upto M (p.invariant φ) ρ n
  · rw [p.invariant_iff,p.base]
    exact hb
  · intro i hi ih
    obtain ⟨hw,h⟩ := hs i hi _ ((p.invariant_iff M φ ρ i).mp ih)
    rw [p.invariant_iff,p.transition M ρ i hw]
    exact h

end Loop

end Internal
end FeasibleLowerBounds
