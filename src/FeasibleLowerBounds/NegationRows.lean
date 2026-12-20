module
public import FeasibleLowerBounds.NegationScan

/-! Prove the source and sign equations for the completed scan, including nonstandard predecessor chains, by open induction. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Chain
open Link

def stable : OpenFormula (.num :: .num :: Args) :=
  let a := LFPNumTerm.var (Γ := .num :: .num :: Args) (.there .here)
  let W := LFPNumTerm.var (Γ := .num :: .num :: Args) (.there (.there .here))
  let f := term W (.svar (.there (.there (.there .here)))) (.svar (.there (.there (.there (.there .here)))))
  let atA := fun k => rowTerm (f k) (.add W .one) a
  .imp (.leNum (.add a .one) (.var .here)) (.eqStr (atA (.var .here)) (atA (.add a .one)))

variable (s : M.Num) (K T : M.Str)
local notation "m" => M.add s M.one
local notation "E" => M.toLFPInterp
local notation "ρ" => data M s K T
local notation "st" => state M s K T
local notation "U" => atRow M s K T

theorem stable_iff (a j : M.Num) :
    stable.Realize E (ScopedEnv.cons j (ScopedEnv.cons a ρ)) ↔
      (M.lt a j → row M (st j) m a = row M (st (M.add a M.one)) m a) := by
  simp only [stable,OpenFormula.Realize,LFPNumTerm.eval,rowTerm_spec,term_spec]
  exact imp_congr (succ_le M) Iff.rfl

theorem prior {a k : M.Num} (ha : M.lt a k) :
    row M (st k) m a = row M (st (M.add a M.one)) m a := by
  refine (stable_iff M s K T a k).mp (upto M stable (ScopedEnv.cons a ρ) k ?_ ?_) ha
  · exact (stable_iff M s K T a _).mpr fun h => (ltZero M _ h).elim
  intro j _ ih
  apply (stable_iff M s K T a _).mpr
  intro h
  by_cases he : a = j
  · rw [he]
  have hj : M.lt a j := ⟨(M.b11 _ _).mpr h,he⟩
  rw [update,Append.prior M _ _ _ _ hj]
  exact (stable_iff M s K T a j).mp ih hj

theorem last {a v : M.Num} (ha : M.lt a s) (hv : M.lt v m) :
    M.bit (U a) v ↔ M.bit (next.eval E (stage M s K T a)) v := by
  rw [atRow,prior M s K T ha,update,Append.entry_iff M _ _ _ _ (reflN M a) hv]
  simp

theorem base {a v : M.Num} (ha : M.lt a s) (hn : ¬M.bit K a) (hv : M.lt v m) :
    M.bit (U a) v ↔ v = a := by
  rw [last M s K T ha hv,next,Branch.cond_no M (.bit neg i) (stage M s K T a) _ _ hn]
  change M.bit (Petal.extend M (Count.empty M) m a) v ↔ _
  simp [Petal.extend_iff,hv,Count.empty_bits]

theorem step {a v : M.Num} (ha : M.lt a s) (hn : M.bit K a) (hc : M.lt (child M s T a) a)
    (hv : M.lt v m) : M.bit (U a) v ↔ Network.toggle (v = s) (M.bit (U (child M s T a)) v) := by
  rw [last M s K T ha hv,next,Branch.cond_yes M (.bit neg i) (stage M s K T a) _ _ hn,flip_iff M n _ (stage M s K T a) hv,
    rowTerm_spec,pointer_spec]
  change Network.toggle (v = s) (M.bit (row M (st a) m (child M s T a)) v) ↔ _
  rw [atRow,prior M s K T hc,prior M s K T (ltLe M hc ha.1)]

theorem source {a v : M.Num} (ha : M.lt a s) (hn : M.bit K a) (hc : M.lt (child M s T a) a)
    (hv : M.lt v s) : M.bit (U a) v ↔ M.bit (U (child M s T a)) v := by
  rw [step M s K T ha hn hc (ltLe M hv (succN M _).1)]
  simp [Network.toggle,hv.2]

theorem opposite {a : M.Num} (ha : M.lt a s) (hn : M.bit K a) (hc : M.lt (child M s T a) a) :
    M.bit (U a) s ↔ ¬M.bit (U (child M s T a)) s := by
  rw [step M s K T ha hn hc (succN M s)]
  simp [Network.toggle]

end Chain


end FeasibleLowerBounds.Internal.Restriction
