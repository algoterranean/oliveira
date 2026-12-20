module
public import FeasibleLowerBounds.OrderedTrace

/-! Open prefix induction gives uniqueness on all valid wire indices for any two traces satisfying the ordered gate equations. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Ordered
open Weighted.Data (shift shift_matches)
open Link Network
variable (C : Ordered Γ)

def matchPrefix : OpenFormula [.num,.str,.str] :=
  .not (Matrix.someBelow (.var .here) (.not (Flip.eqv
    (.bit (.svar (.there (.there .here))) (.var .here))
    (.bit (.svar (.there (.there (.there .here)))) (.var .here)))))

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => C.width.eval E ρ
local notation "g" => C.gates.eval E ρ
local notation "b" => M.add w (num M 2)
local notation "s" => M.add b g
local notation "T" => C.edges.eval E ρ
local notation "K" => C.neg.eval E ρ
local notation "A" => C.conj.eval E ρ
local notation "U" => Chain.atRow M s K T
local notation "D" => network C

theorem prefix_iff (X Y : M.Str) (a : M.Num) :
    matchPrefix.Realize E (ScopedEnv.cons a (ScopedEnv.cons X (Count.on M Y))) ↔
    ∀ i, M.lt i a → (M.bit X i ↔ M.bit Y i) := by
  simp only [matchPrefix,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,not_not,Flip.eqv_iff]
  rfl

theorem unique (ho : C.ordered M ρ) {Z X Y : M.Str}
    (hx : C.evaluates M ρ Z X) (hy : C.evaluates M ρ Z Y) :
    ∀ i, M.lt i s → (M.bit X i ↔ M.bit Y i) := by
  apply (prefix_iff M X Y s).mp
  apply upto M matchPrefix (ScopedEnv.cons X (Count.on M Y))
  · exact (prefix_iff M X Y _).mpr (fun i hi => (ltZero M _ hi).elim)
  intro i hi h
  have ih := (prefix_iff M X Y i).mp h
  apply (prefix_iff M X Y _).mpr
  intro j hj
  by_cases he : j = i
  · subst j
    by_cases hg : M.le b i
    · by_cases hn : M.bit K i
      · rw [(hx _ hi).2.1 hg hn,(hy _ hi).2.1 hg hn,ih _ ((ho _ hi).1 hn).2.1]
      rw [(hx _ hi).2.2 hg hn,(hy _ hi).2.2 hg hn]
      exact gate_congr M C ρ fun j hj e => ih j ((ho _ hi).2 hg j hj e)
    rw [(hx _ hi).1 hg,(hy _ hi).1 hg]
  exact ih _ ⟨(M.b11 _ _).mpr hj,he⟩

end Ordered


end FeasibleLowerBounds.Internal.Restriction
