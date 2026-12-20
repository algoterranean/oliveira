module
public import FeasibleLowerBounds.Start

/-! A uniform doubling estimate for fixed powers, proved inside arbitrary VPV models. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})
open Small Descent

instance addAssociative : Std.Associative M.add := ⟨addAssoc M⟩
instance addCommutative : Std.Commutative M.add := ⟨addComm M⟩

theorem cancelMulLe {x a b : M.Num} (hx : M.le M.one x) (h : M.le (M.mul x a) (M.mul x b)) :
    M.le a b := by
  by_contra hn
  have hl := mulStrictL M hx (notLe M hn)
  exact hl.2 (M.b7 _ _ hl.1 h)

namespace Binary
variable {x : M.Num}

theorem cross (hx : M.le M.one x) (a : M.Num) :
    M.le (M.mul (M.add x a) (M.add x M.one))
      (M.mul (M.add x (M.add (M.add a a) M.one)) x) := by
  rw [M.b6,mulComm M (M.add x a) x,mulAdd]
  apply M.le_trans (addMono M (reflN M _) (addMono M (reflN M _) (mulLower M hx a)))
  rw [mulComm M (M.add x (M.add (M.add a a) M.one)),mulAdd,M.b6,mulAdd]
  have he : M.add (M.add (M.mul x x) (M.mul x a)) (M.add x (M.mul x a)) =
      M.add (M.mul x x) (M.add (M.add (M.mul x a) (M.mul x a)) x) := by ac_rfl
  rw [he]
  exact reflN _ _

theorem increment (hx : M.le M.one x) (k : ℕ) :
    M.le (M.mul x (pow M (M.add x M.one) k))
      (M.mul (M.add x (num M (2^k-1))) (pow M x k)) := by
  induction k with
  | zero =>
    change M.le (M.mul x M.one) (M.mul (M.add x M.zero) M.one)
    rw [M.b3]; exact reflN _ _
  | succ k ih =>
    have hp : 0 < 2^k := Nat.pow_pos (by omega)
    have he : 2^(k+1)-1 = (2^k-1)+(2^k-1)+1 := by rw [Nat.pow_succ]; omega
    rw [he,Small.succ M ((2^k-1)+(2^k-1)),Small.add,pow,pow.eq_2,← mulAssoc]
    apply M.le_trans (mulMonoR M ih _)
    rw [show ∀ a b c : M.Num, M.mul (M.mul a b) c = M.mul (M.mul a c) b from
      fun a b c => by ac_rfl]
    apply M.le_trans (mulMonoR M (cross M hx (num M (2^k-1))) _)
    rw [mulAssoc,mulComm M x (pow M x k)]
    exact reflN _ _

theorem doubling {k : ℕ} (hx : M.le (num M (2^k)) x) :
    M.le (pow M (M.add x M.one) k) (M.mul (pow M x k) (two M)) := by
  have h₁ := M.le_trans (numPos M (show 1 ≤ 2^k from Nat.pow_pos (by omega))) hx
  have ha := M.le_trans ((Small.le_iff M).mpr (Nat.sub_le (2^k) 1)) hx
  apply cancelMulLe M h₁
  apply M.le_trans (increment M h₁ k)
  apply M.le_trans (mulMonoR M (addMono M (reflN M x) ha) _)
  rw [← twice]
  exact (show M.mul (M.mul x (two M)) (pow M x k) = M.mul x (M.mul (pow M x k) (two M))
    by ac_rfl) ▸ reflN M _


variable (w : M.Num)

theorem on_standard {t : ℕ} (hw : M.le M.one w) (hl : M.le (num M t) (digits M w)) :
    Product.power M (cap M w) (two M) (num M t) = num M (2^t) := by
  rw [numPower,← two_eq]
  have h : M.le (M.add M.zero (num M t)) (digits M w) := by rwa [zeroAdd]
  have he := Product.block M _ _ _ (exact M w hw) t h
  rwa [zeroAdd,Product.power_zero,oneMul] at he

theorem past {t : ℕ} (hw : M.le (num M (2^t)) w) : M.lt (num M t) (digits M w) := by
  have hpos := M.le_trans (numPos M (show 1 ≤ 2^t from Nat.pow_pos (by omega))) hw
  apply notLe M
  intro hn
  obtain ⟨i,hi,he⟩ := Small.below M hn
  have hle := M.le_trans ((Small.le_iff M).mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hi)) hw
  have h := above M w hpos
  rw [he,on_standard M w hpos (by rw [← he]; exact reflN _ _)] at h
  exact (ltLe M h hle).2 rfl

local notation "L" => digits M w
local notation "F" => Product.power M (cap M w) (two M)
theorem saving {c k t : ℕ} (h₀ : 2^k ≤ t) (ht : 2*c*t^k < 2^t)
    (hw : M.le (num M (2^t)) w) :
    M.lt (M.mul (num M c) (pow M L k)) w := by
  let a := num M (2*c)
  have hp := M.le_trans (numPos M (show 1 ≤ 2^t from Nat.pow_pos (by omega))) hw
  have hL := past M w hw
  have hb : M.lt (M.mul a (pow M (num M t) k)) (F (num M t)) := by
    rw [on_standard M w hp hL.1,← numPower,← Small.mul]
    exact (succ_le M).mp ((Small.le_iff M).mpr ht)
  have hi := ((Track.const (num M t)).le Track.input).imp
    (((Track.const a).mul (Track.input.pow k)).lt (Product.power_track (b := cap M w) (Q := two M)))
  have h : M.lt (M.mul a (pow M L k)) (F L) := by
    refine Definable.upto M hi L ?_ ?_ L (reflN M _) hL.1
    · intro hl
      have he := M.b7 _ _ hl (M.b9 _)
      rw [← he]
      exact hb
    intro i hlt ih ha
    by_cases he : num M t = M.add i M.one
    · rw [← he]; exact hb
    have hh := (M.b11 _ _).mpr (show M.lt (num M t) (M.add i M.one) from ⟨ha,he⟩)
    have hd := doubling M (M.le_trans ((Small.le_iff M).mpr h₀) hh)
    rw [(exact M w hp).step hlt]
    apply leLt M (mulMonoL M a hd)
    rw [← mulAssoc]
    exact mulStrictR M (two_pos M) (ih hh)
  have hg := ltLe M h (upper M w hp L)
  unfold a cap at hg
  rw [Small.mul,← two_eq,mulAssoc,mulComm M w] at hg
  exact stripMul M hg

end Binary

end Internal
end FeasibleLowerBounds
