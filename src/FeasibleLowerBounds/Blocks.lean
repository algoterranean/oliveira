module
public import FeasibleLowerBounds.Binary

/-! Group a variable number of factors into fixed-size blocks. Compare each block to a fixed power of two. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


open Descent Small
variable (M : VPVModel.{u})

theorem powOfOne (d : ℕ) : pow M M.one d = M.one := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow,mulOne,ih]

namespace Product
variable (B Q i : M.Num)

theorem step_le :
    M.le (power M B Q (M.add i M.one)) (M.mul (power M B Q i) Q) := by
  let ρ := num1 M Q
  let η : Context M [.num,.num] := ScopedEnv.cons B ρ
  let F := loop base
  have h : M.len (F.update M η i (F.value M η i)) = M.mul (power M B Q i) Q :=
    update M base ρ B i _
  rw [← h]
  apply leFromBits
  intro j hj
  exact M.l1 _ _ ((M.limRec_succ F.init F.step F.cap i η j).mp hj).2

theorem block_le (d : ℕ) :
    M.le (power M B Q (M.add i (num M d))) (M.mul (power M B Q i) (pow M Q d)) := by
  induction d with
  | zero =>
    change M.le (power M B Q (M.add i M.zero)) (M.mul (power M B Q i) M.one)
    rw [M.b3,mulOne]; exact reflN _ _
  | succ d ih =>
    rw [Small.succ,M.b4,pow.eq_2,← mulAssoc]
    exact M.le_trans (step_le M _ _ _) (mulMonoR M ih _)

theorem block {n : M.Num} (h : Fits M B Q n) (d : ℕ) (hi : M.le (M.add i (num M d)) n) :
    power M B Q (M.add i (num M d)) = M.mul (power M B Q i) (pow M Q d) := by
  induction d with
  | zero =>
    change power M B Q (M.add i M.zero) = M.mul (power M B Q i) M.one
    rw [M.b3,mulOne]
  | succ d ih =>
    rw [Small.succ,M.b4,succ_le] at hi
    rw [Small.succ,M.b4,h.step hi,ih hi.1,pow.eq_2,mulAssoc]

end Product

namespace Binary
open Product
variable (w Q : M.Num) (k d : ℕ)
local notation "L" => digits M w
local notation "F" => power M (cap M w) (two M)
local notation "K" => num M k
local notation "B" => pow M (cap M w) d

variable (hw : M.le M.one w)
  (hk : M.le (Descent.pow M Q k) (Descent.pow M (two M) d))
include hw hk

theorem blocks :
    ∀ i, M.le i L → M.le (power M B Q (M.mul i K)) (pow M (F i) d) := by
  have h := ((power_track (M := M) (b := B) (Q := Q)).comp
    (Track.input.mul (Track.const K))).le
      ((power_track (b := cap M w) (Q := two M)).pow d)
  apply Definable.upto M h L
  · rw [zeroMul,power_zero,power_zero,powOfOne]; exact reflN _ _
  intro i hi ih
  rw [succMul,(exact M w hw).step hi,powMul]
  exact M.le_trans (block_le M _ _ _ k) (mulMonoBoth M ih hk)

theorem group_fits (hq : M.le M.one Q) : Fits M B Q (M.mul L K) := by
  refine ⟨powPos M (exact M w hw).start _,fun i hi => ?_⟩
  obtain ⟨a,ha,j,hj,hij⟩ := Rectangle.unpair M K hi
  obtain ⟨l,_,he⟩ := Small.below M hj.1
  subst j
  have hlt : l+1 ≤ k := (Small.le_iff M).mp ((succ_le M).mpr hj)
  have hx := blocks M w Q k d hw hk a ha.1
  rw [← hij,Link.coord]
  have hc := mulMonoR M (M.le_trans (block_le M B Q (M.mul a K) l) (mulMonoR M hx _)) Q
  rw [mulAssoc] at hc
  have hs := M.le_trans (pow_mono M hq hlt) hk
  have ht := M.le_trans hc (mulMonoL M _ hs)
  rw [← powMul,← (exact M w hw).step ha] at ht
  exact M.le_trans ht (powMono M (upper M w hw _) d)

end Binary

end Internal
end FeasibleLowerBounds
