module
public import FeasibleLowerBounds.GateRule

/-! An internal size invariant for migrating a compressed table from the raw workspace into its permanent gate register. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Reduce
open Layer Register Family Observe

def tightTest (q : ℕ) : OpenFormula Observe.Stage :=
  .leNum (.len (matrix q)) (.mul (Observe.length q) (env.natT n))

variable (M : VPVModel.{u}) (T : M.Str) (w N r P : M.Num) (q : ℕ)

def tight (X : M.Str) := M.le (M.len (rows M w N X)) (M.mul (h M w N X) w)

theorem tight_iff (i : M.Num) :
    (tightTest q).Realize M.toLFPInterp (Observe.args M T w N r P T i) ↔
      tight M w N (state M T w N r P q i) := by
  simp only [tightTest,OpenFormula.Realize,LFPNumTerm.eval,matrix,Observe.length,
    get_spec,read_spec,state_spec]
  rfl

theorem tight_put (m : M.Num) (X : M.Str) (ha : M.le m N)
    (hx : M.le (M.len X) (M.mul m w)) : tight M w N (put M (M.mul N w) m X) := by
  have hl := M.le_trans hx (mulMonoR M ha w)
  rw [tight,h,rows,read_put M _ _ _ _ ha,get_put M _ _ _ hl]
  exact hx

theorem output_tight (hr : r = Small.num M q) (hp : M.lt M.one P)
    (ht : regular M T w N r) (hs : M.le (M.len T) (M.mul N w)) :
    tight M w N ((output q).eval M.toLFPInterp (data M T w N r P)) := by
  rw [output_spec]
  have he := tight_iff M T w N r P q
  apply (he N).mp
  apply upto M (tightTest q) (ScopedEnv.cons T (data M T w N r P)) N
  · apply (he _).mpr
    have hb : state M T w N r P q M.zero = put M (M.mul N w) N T :=
      (prog q).base M (data M T w N r P)
    rw [hb]
    exact tight_put M w N N T (reflN _ _) hs
  intro i _ hi
  apply (he _).mpr
  rw [state_succ M T w N r P q hr hp ht hs]
  let X := state M T w N r P q i
  by_cases hx : done M w N r P q X
  · rw [freeze M T w N r P q i hx]
    exact (he i).mp hi
  have hv := Reduce.invariant M T w N r P q hr hp ht hs i
  have ha := (Family.step M (rows M w N X) w (h M w N X) r P q hr hp hv.2.2.1 hx).1
  have hu := active M T w N r P q i hx
  dsimp only at hu
  rw [hu]
  exact tight_put M w N _ _ (M.le_trans ha.1 hv.2.1) (Compact.length M _ _ _ _ _)

end Reduce

end Internal
end FeasibleLowerBounds
