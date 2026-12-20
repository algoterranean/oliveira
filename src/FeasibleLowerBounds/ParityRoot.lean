module
public import FeasibleLowerBounds.ParityRefuter
public import FeasibleLowerBounds.RefuterProof

/-! Bounded square-root scans for §6.2 in every VPV model. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

def aboveSquare : OpenFormula [.num,.num] :=
  let i := LFPNumTerm.var (Γ := [.num,.num]) .here
  let x := LFPNumTerm.var (Γ := [.num,.num]) (.there .here)
  .leNum (.add x .one) (.mul (.add i .one) (.add i .one))

def sqrtTerm (W : LFPNumTerm Γ) :=
  LFPNumTerm.minNum Binary.limit aboveSquare (.consNum W .nil)

def root (n : M.Num) := M.minNumVal Binary.limit aboveSquare (num1 M n)

theorem sqrt_spec (n : M.Num) :
    M.le (M.mul (root M n) (root M n)) n ∧
    M.lt n (M.mul (M.add (root M n) M.one) (M.add (root M n) M.one)) := by
  have hs := succN M n
  have he := leLt M (reflN M n) hs
  have hp := one_le M (Ne.symm (leLt M (M.b9 _) hs).2)
  have h := Digit.found M Binary.limit aboveSquare (num1 M n) (i := n) hs
    (mulLower M hp (M.add n M.one))
  refine ⟨?_,(succ_le M).mp h.2⟩
  by_cases hz : root M n = M.zero
  · rw [hz,M.b5]; exact M.b9 _
  obtain ⟨y,_,hy⟩ := M.b12 hz
  by_contra hn
  have hl : M.lt y (root M n) := by rw [← hy]; exact succN M _
  have hu := (succ_le M).mpr (notLe M hn)
  rw [← hy] at hu
  exact M.minNum_minimal Binary.limit aboveSquare (num1 M n) y hl hu

theorem root_le (n : M.Num) : M.le (root M n) n := by
  by_cases hz : root M n = M.zero
  · rw [hz]; exact M.b9 _
  exact M.le_trans (mulLower M (one_le M hz) _) (sqrt_spec M n).1

theorem le_root (x n : M.Num) : M.le x (root M n) ↔ M.le (M.mul x x) n := by
  refine ⟨fun h => M.le_trans (mulMonoBoth M h h) (sqrt_spec M n).1,fun h => ?_⟩
  by_contra hn
  have hl := (succ_le M).mpr (notLe M hn)
  exact (ltLe M (sqrt_spec M n).2 (M.le_trans (mulMonoBoth M hl hl) h)).2 rfl

def iter (n : M.Num) : ℕ → M.Num
  | 0 => n
  | j+1 => root M (iter n j)

def iterTerm (W : LFPNumTerm Γ) : ℕ → LFPNumTerm Γ
  | 0 => W
  | j+1 => sqrtTerm (iterTerm W j)

theorem iter_eval (W : LFPNumTerm Γ) (j : ℕ) (ρ : Context M Γ) :
    (iterTerm W j).eval M.toLFPInterp ρ = iter M (W.eval M.toLFPInterp ρ) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (root M) ih

theorem le_iter (x n : M.Num) (j : ℕ) :
    M.le x (iter M n j) ↔ M.le (pow M x (2^j)) n := by
  induction j generalizing x with
  | zero => simp only [iter,pow_zero,powOne]
  | succ j ih =>
    rw [iter,le_root,ih,Nat.pow_succ,Nat.mul_comm (2^j),← powPow,pow.eq_2 M x 1,powOne]

theorem anti (n : M.Num) {i d : ℕ} (h : i ≤ d) : M.le (iter M n d) (iter M n i) := by
  induction h with
  | refl => exact reflN _ _
  | step _ ih => exact M.le_trans (root_le _ _) ih

theorem iter_upper {n : M.Num} {d : ℕ} (h : M.le M.one (iter M n d)) :
    M.le n (M.mul (num M (2^(2^d))) (pow M (iter M n d) (2^d))) := by
  let b := iter M n d
  have hlt : M.lt b (M.mul (num M 2) b) := by
    rw [← Binary.two_eq,mulComm,Binary.twice]
    exact (succ_le M).mp (addMono M (reflN M _) h)
  rw [numPower,← powMul]
  apply (notLe M _).1
  intro hn
  exact hlt.2 (M.b7 _ _ hlt.1 ((le_iter M _ _ d).mpr hn))

end FeasibleLowerBounds.Internal.Restriction
