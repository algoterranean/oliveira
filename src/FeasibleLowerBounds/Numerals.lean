module
public import FeasibleLowerBounds.Simulation

/-! Arithmetic in a VPV model. External iteration is used only for standard exponents and fixed numerals. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

theorem zeroMul (a : M.Num) : M.mul M.zero a = M.zero := by
  let φ : OpenFormula [.num] := .eqNum (.mul .zero (.var .here)) .zero
  refine M.open_ind φ ScopedEnv.empty (M.b5 _) ?_ a
  intro i ih
  exact (M.b6 _ _).trans ((M.b3 _).trans ih)

theorem mulOne (a : M.Num) : M.mul a M.one = a := by
  conv => lhs; rhs; rw [← zeroAdd M M.one]
  rw [M.b6,M.b5,zeroAdd]

theorem mulComm (a b : M.Num) : M.mul a b = M.mul b a := by
  let x := LFPNumTerm.var (Γ := [.num,.num]) .here
  let y := LFPNumTerm.var (Γ := [.num,.num]) (.there .here)
  let φ := OpenFormula.eqNum (.mul y x) (.mul x y)
  refine M.open_ind φ (num1 M a) ((M.b5 a).trans (zeroMul M a).symm) ?_ b
  intro i ih
  change M.mul a (M.add i M.one) = M.mul (M.add i M.one) a
  rw [M.b6,succMul]
  exact congrArg (fun x => M.add x a) ih

theorem mulAdd (a b c : M.Num) : M.mul a (M.add b c) = M.add (M.mul a b) (M.mul a c) := by
  let x := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there .here)
  let y := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there (.there .here))
  let z := LFPNumTerm.var (Γ := [.num,.num,.num]) .here
  let φ := OpenFormula.eqNum (.mul x (.add y z)) (.add (.mul x y) (.mul x z))
  refine M.open_ind φ (num2 M a b) ?_ ?_ c
  · change M.mul a (M.add b M.zero) = M.add (M.mul a b) (M.mul a M.zero)
    rw [M.b3,M.b5,M.b3]
  · intro i ih
    change M.mul a (M.add b i) = M.add (M.mul a b) (M.mul a i) at ih
    change M.mul a (M.add b (M.add i M.one)) = M.add (M.mul a b) (M.mul a (M.add i M.one))
    rw [M.b4,M.b6,ih,M.b6,addAssoc]

theorem mulAssoc (a b c : M.Num) : M.mul (M.mul a b) c = M.mul a (M.mul b c) := by
  let x := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there .here)
  let y := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there (.there .here))
  let z := LFPNumTerm.var (Γ := [.num,.num,.num]) .here
  let φ := OpenFormula.eqNum (.mul (.mul x y) z) (.mul x (.mul y z))
  refine M.open_ind φ (num2 M a b) ?_ ?_ c
  · change M.mul (M.mul a b) M.zero = M.mul a (M.mul b M.zero)
    rw [M.b5,M.b5,M.b5]
  · intro i ih
    change M.mul (M.mul a b) i = M.mul a (M.mul b i) at ih
    change M.mul (M.mul a b) (M.add i M.one) = M.mul a (M.mul b (M.add i M.one))
    rw [M.b6,ih,M.b6,mulAdd]

namespace Small
open Descent
def num (k : ℕ) := shift M M.zero k

theorem succ (i : ℕ) : num M (i+1) = M.add (num M i) M.one := rfl
theorem one : num M 1 = M.one := zeroAdd M M.one
theorem add (i j : ℕ) : num M (i+j) = M.add (num M i) (num M j) := by
  induction j with
  | zero => exact (M.b3 _).symm
  | succ j ih => rw [← Nat.add_assoc,succ,ih,succ M j,M.b4]

theorem mul (i j : ℕ) : num M (i*j) = M.mul (num M i) (num M j) := by
  induction j with
  | zero => exact (M.b5 _).symm
  | succ j ih => rw [Nat.mul_succ,add,ih,succ M j,M.b6]

theorem below {a : M.Num} {q : ℕ} (h : M.le a (num M q)) :
    ∃ i ≤ q, a = num M i := by
  induction q with
  | zero => exact ⟨0,le_rfl,M.b7 _ _ h (M.b9 _)⟩
  | succ q ih =>
    by_cases he : a = num M (q+1)
    · exact ⟨q+1,le_rfl,he⟩
    obtain ⟨i,hi,rfl⟩ := ih ((M.b11 _ _).mpr ⟨h,he⟩)
    exact ⟨i,by omega,rfl⟩

theorem le_iff {i j : ℕ} : M.le (num M i) (num M j) ↔ i ≤ j := by
  refine ⟨fun h => ?_,Layers.shift_mono M M.zero⟩
  by_contra! hn
  have he := Layers.shift_mono M M.zero hn
  exact (succN M (num M j)).2 (M.b7 _ _ (succN M _).1 (M.le_trans he h))

theorem pow_add (a : M.Num) (i j : ℕ) :
    pow M a (i+j) = M.mul (pow M a i) (pow M a j) := by
  induction j with
  | zero => exact (mulOne M _).symm
  | succ j ih => rw [← Nat.add_assoc,pow,ih,pow.eq_2,mulAssoc]

theorem pow_mono {a : M.Num} (ha : M.le M.one a) {i j : ℕ} (h : i ≤ j) :
    M.le (pow M a i) (pow M a j) := by
  induction h with
  | refl => exact reflN _ _
  | @step j _ ih =>
    have he := mulMonoL M (pow M a j) ha
    rw [mulOne] at he
    exact M.le_trans ih he

end Small

end Internal
end FeasibleLowerBounds
