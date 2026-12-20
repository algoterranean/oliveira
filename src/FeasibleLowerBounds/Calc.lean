module
public import FeasibleLowerBounds.Refute

/-! Order, multiplication and fixed standard powers for the numerical estimates. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})
open Small Descent

instance mulAssociative : Std.Associative M.mul := ⟨mulAssoc M⟩
instance mulCommutative : Std.Commutative M.mul := ⟨mulComm M⟩

theorem mulShuffle (a b c d : M.Num) :
    M.mul (M.mul a b) (M.mul c d) = M.mul (M.mul a c) (M.mul b d) := by ac_rfl

theorem oneMul (x : M.Num) : M.mul M.one x = x := (mulComm M _ _).trans (mulOne _ _)

theorem mulLower {x : M.Num} (h : M.le M.one x) (y : M.Num) : M.le y (M.mul x y) := by
  have hh := mulMonoR M h y
  rwa [oneMul] at hh

theorem mulPos {a b : M.Num} (ha : M.le M.one a) (hb : M.le M.one b) :
    M.le M.one (M.mul a b) := M.le_trans hb (mulLower M ha _)

theorem mulStrictL {a b c : M.Num} (ha : M.le M.one a) (h : M.lt b c) :
    M.lt (M.mul a b) (M.mul a c) := by
  have he := mulMonoL M a ((succ_le M).mpr h)
  rw [M.b6] at he
  exact (succ_le M).mp (M.le_trans (addMono M (reflN M _) ha) he)

theorem mulStrictR {a b c : M.Num} (hc : M.le M.one c) (h : M.lt a b) :
    M.lt (M.mul a c) (M.mul b c) := by
  rw [mulComm M a,mulComm M b]
  exact mulStrictL M hc h

theorem stripMul {a b c : M.Num} (h : M.lt (M.mul a b) (M.mul a c)) : M.lt b c :=
  notLe M fun hh => h.2 (M.b7 _ _ h.1 (mulMonoL M _ hh))

theorem powOne (x : M.Num) : pow M x 1 = x := oneMul M _

theorem powPos {x : M.Num} (h : M.le M.one x) (d : ℕ) :
    M.le M.one (pow M x d) := pow_mono M h (Nat.zero_le d)

theorem powMono {x y : M.Num} (h : M.le x y) (d : ℕ) :
    M.le (pow M x d) (pow M y d) := by
  induction d with
  | zero => exact reflN _ _
  | succ d ih => exact mulMonoBoth M ih h

theorem powStrict {x y : M.Num} (h : M.lt x y) {d : ℕ} (hd : 0 < d) :
    M.lt (pow M x d) (pow M y d) := by
  cases d with
  | zero => omega
  | succ d =>
    have hy := one_le M (Ne.symm (leLt M (M.b9 _) h).2)
    exact leLt M (mulMonoR M (powMono M h.1 d) _) (mulStrictL M (powPos M hy _) h)

theorem powMul (x y : M.Num) (d : ℕ) :
    pow M (M.mul x y) d = M.mul (pow M x d) (pow M y d) := by
  induction d with
  | zero => exact (mulOne M _).symm
  | succ d ih => rw [pow,ih,pow.eq_2,pow.eq_2,mulShuffle]

theorem powPow (x : M.Num) (d e : ℕ) : pow M (pow M x d) e = pow M x (d*e) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Nat.mul_succ,pow_add M x (d*e) d,pow,ih]

theorem numPower (a d : ℕ) : num M (a^d) = pow M (num M a) d := by
  induction d with
  | zero => exact Small.one M
  | succ d ih => rw [Nat.pow_succ,Small.mul,ih]; rfl

theorem numPos {a : ℕ} (h : 1 ≤ a) : M.le M.one (num M a) := by
  rw [← Small.one M]
  exact (Small.le_iff M).mpr h

theorem Track.pow {M : VPVModel.{u}} {f : M.Num → M.Num} (h : Track M f) (d : ℕ) :
    Track M (fun i => Descent.pow M (f i) d) := by
  induction d with
  | zero => exact Track.const _
  | succ d ih => exact ih.mul h

end Internal
end FeasibleLowerBounds
