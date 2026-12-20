module
public import FeasibleLowerBounds.Loop

/-! Elementary order and addition laws used by the internal prefix sums. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

def num1 (a : M.Num) : Context M [.num] := ScopedEnv.cons a ScopedEnv.empty
def num2 (a b : M.Num) : Context M [.num,.num] := ScopedEnv.cons a (num1 M b)

theorem zeroAdd (a : M.Num) : M.add M.zero a = a := by
  let p : OpenFormula [.num] := .eqNum (.add .zero (.var .here)) (.var .here)
  refine M.open_ind p ScopedEnv.empty (M.b3 _) ?_ a
  intro x ih
  exact (M.b4 _ _).trans (congrArg (fun z => M.add z M.one) ih)

theorem succAdd (a b : M.Num) :
    M.add (M.add a M.one) b = M.add (M.add a b) M.one := by
  let x := LFPNumTerm.var (Γ := [.num,.num]) .here
  let y := LFPNumTerm.var (Γ := [.num,.num]) (.there .here)
  let p := OpenFormula.eqNum (.add (.add y .one) x) (.add (.add y x) .one)
  refine M.open_ind p (num1 M a) ?_ ?_ b
  · change M.add (M.add a M.one) M.zero = M.add (M.add a M.zero) M.one
    rw [M.b3,M.b3]
  · intro i ih
    change M.add (M.add a M.one) i = M.add (M.add a i) M.one at ih
    change M.add (M.add a M.one) (M.add i M.one) = M.add (M.add a (M.add i M.one)) M.one
    rw [M.b4,ih,M.b4]

theorem addComm (a b : M.Num) : M.add a b = M.add b a := by
  let x := LFPNumTerm.var (Γ := [.num,.num]) .here
  let y := LFPNumTerm.var (Γ := [.num,.num]) (.there .here)
  let p := OpenFormula.eqNum (.add y x) (.add x y)
  refine M.open_ind p (num1 M a) ((M.b3 a).trans (zeroAdd M a).symm) ?_ b
  intro i ih
  exact (M.b4 a i).trans ((congrArg (fun z => M.add z M.one) ih).trans (succAdd M i a).symm)

theorem addAssoc (a b c : M.Num) : M.add (M.add a b) c = M.add a (M.add b c) := by
  let x := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there .here)
  let y := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there (.there .here))
  let z := LFPNumTerm.var (Γ := [.num,.num,.num]) .here
  let p := OpenFormula.eqNum (.add (.add x y) z) (.add x (.add y z))
  refine M.open_ind p (num2 M a b) ?_ ?_ c
  · change M.add (M.add a b) M.zero = M.add a (M.add b M.zero)
    rw [M.b3,M.b3]
  · intro i ih
    change M.add (M.add a b) i = M.add a (M.add b i) at ih
    change M.add (M.add a b) (M.add i M.one) = M.add a (M.add b (M.add i M.one))
    rw [M.b4,ih,M.b4 b,M.b4 a]

theorem swapAdd (a b c : M.Num) :
    M.add (M.add a b) c = M.add (M.add a c) b := by
  rw [addAssoc,addComm M b,← addAssoc]

theorem addMonoR {a b : M.Num} (h : M.le a b) (c : M.Num) :
    M.le (M.add a c) (M.add b c) := by
  let x := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there .here)
  let y := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there (.there .here))
  let z := LFPNumTerm.var (Γ := [.num,.num,.num]) .here
  let p := OpenFormula.leNum (.add x z) (.add y z)
  refine M.open_ind p (num2 M a b) ?_ ?_ c
  · change M.le (M.add a M.zero) (M.add b M.zero)
    rwa [M.b3,M.b3]
  · intro i ih
    change M.le (M.add a (M.add i M.one)) (M.add b (M.add i M.one))
    rw [M.b4,M.b4]
    exact (succ_le M).mpr ((M.b11 _ _).mp ih)

theorem addMono {a b c d : M.Num} (h : M.le a b) (g : M.le c d) :
    M.le (M.add a c) (M.add b d) := by
  apply M.le_trans (addMonoR M h c)
  rw [addComm M b c,addComm M b d]
  exact addMonoR M g b

theorem one_le {x : M.Num} (h : x ≠ M.zero) : M.le M.one x := by
  have he := (succ_le M).mpr (show M.lt M.zero x from ⟨M.b9 _,Ne.symm h⟩)
  rwa [zeroAdd] at he

end Internal
end FeasibleLowerBounds
