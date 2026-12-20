module
public import FeasibleLowerBounds.Blocks
public import FeasibleLowerBounds.Coloring

/-! The strict initial score bound, by induction through the binary digits of the number of vertices. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


open Small Descent
variable (M : VPVModel.{u})

theorem Product.Fits.positive {M : VPVModel.{u}} {b Q n : M.Num}
    (h : Fits M b Q n) (hq : M.le M.one Q) : M.le M.one (power M b Q n) := by
  have ha := (Track.const M.one).le (power_track (b := b) (Q := Q))
  refine Definable.upto M ha n ?_ ?_ n (reflN M _)
  · rw [power_zero]; exact reflN _ _
  intro i hi ih
  rw [h.step hi]
  exact mulPos M ih hq

namespace Binary
open Product

variable (w b Q G : M.Num) (k t : ℕ)
local notation "L" => digits M w
local notation "F" => power M (cap M w) (two M)
local notation "K" => num M k
local notation "p" => M.mul L K

theorem grouped (hw : M.le M.one w)
    (hf : Fits M b Q p)
    (hg : M.le (M.mul (pow M (two M) t) (pow M G k)) (pow M Q k)) :
    M.le (M.mul (pow M (F L) t) (power M b G p)) (power M b Q p) := by
  have hm := Track.input.mul (Track.const K)
  have h := (((power_track (b := cap M w) (Q := two M)).pow t).mul
    ((power_track (b := b) (Q := G)).comp hm)).le ((power_track (b := b) (Q := Q)).comp hm)
  refine Definable.upto M h L ?_ ?_ L (reflN M _)
  · rw [zeroMul,power_zero,power_zero,power_zero,powOfOne,mulOne]; exact reflN _ _
  intro i hi ih
  have hi' := mulMonoR M ((succ_le M).mpr hi) K
  rw [succMul] at hi'
  rw [(exact M w hw).step hi,powMul,succMul,Product.block M b Q _ hf k hi']
  apply M.le_trans (mulMonoL M _ (block_le M b G _ k))
  rw [mulShuffle]
  exact mulMonoBoth M ih hg

theorem budget (hw : M.le M.one w)
    (hf : Fits M b Q p) (hl : M.le M.one G) (hu : M.le G Q)
    (hg : M.le (M.mul (pow M (two M) t) (pow M G k)) (pow M Q k))
    (ht : 0 < t) {m : M.Num} (hm : M.le m (pow M w t)) :
    M.lt (M.mul (power M b G p) m) (power M b Q p) := by
  have hlt := leLt M hm (powStrict M (above M w hw) ht)
  rw [mulComm]
  exact ltLe M (mulStrictR M ((hf.smaller hu).positive hl) hlt)
    (grouped M w b Q G k t hw hf hg)

theorem constant_block {a : ℕ} (ha : 1 ≤ a) :
    M.le (M.mul (pow M (two M) t) (pow M (num M (a-1)) (a*t))) (pow M (num M a) (a*t)) := by
  have h := Nat.pow_le_pow_left (CliqueColoring.block a ha) t
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at h
  have he := (Small.le_iff M).mpr h
  rw [Small.mul,numPower,numPower,numPower,← two_eq] at he
  exact he

theorem constant_cap (a k : ℕ) : M.le (pow M (num M a) k) (pow M (two M) (a*k)) := by
  have h : a ≤ 2^a := Nat.le_of_lt (Nat.lt_two_pow_self)
  have he := (Small.le_iff M).mpr (Nat.pow_le_pow_left h k)
  rw [← Nat.pow_mul,numPower,numPower,← two_eq] at he
  exact he

theorem gap_eq {a : ℕ} (ha : 1 ≤ a) :
    Gap.gap M (num M a) M.one = num M (a-1) := by
  apply addCancelL M (a := M.one)
  rw [Gap.equation M (numPos M ha),← Small.one M,← Small.add,show 1+(a-1) = a by omega]


def count (a t : ℕ) := M.mul (digits M w) (num M (a*t))
def space (a t : ℕ) := pow M (cap M w) (a*(a*t))

theorem exact_products {a : ℕ} (ha : 1 ≤ a) (hw : M.le M.one w) :
    Fits M (space M w a t) (num M a) (count M w a t) :=
  group_fits M w _ _ _ hw (constant_cap M a (a*t)) (numPos M ha)

theorem strict {a : ℕ} (ha : 2 ≤ a) (hw : M.le M.one w) (ht : 0 < t)
    {m : M.Num} (hm : M.le m (pow M w t)) :
    let b := space M w a t
    let P := count M w a t
    M.lt (M.mul (power M b (Gap.gap M (num M a) M.one) P) m) (power M b (num M a) P) := by
  have ha' : 1 ≤ a := by omega
  dsimp only
  rw [gap_eq M ha']
  exact budget M w _ _ _ _ t hw (exact_products M w t ha' hw)
    (numPos M (by omega)) ((Small.le_iff M).mpr (by omega)) (constant_block M t ha') ht hm

end Binary

end Internal
end FeasibleLowerBounds
