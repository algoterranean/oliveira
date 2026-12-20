module
public import FeasibleLowerBounds.Refuter
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! §5.1 and §5.3. Explicit constants for the gate and request counts. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Filter

def rounds (r n : ℕ) := 2*(r+1)*n.size
def width (r n : ℕ) := r*(r^r * rounds r n + r)
def scale (r : ℕ) := r*(2*(r+1)*r^r + r)
def constant (r : ℕ) := (2*(r+1))^(r+1) * (r+1)^2 * 2^r * scale r^(r+1)
def threshold (r : ℕ) := max (2*(r+1)) (r^r)

variable {n r s : ℕ}

theorem storage_factor (s A : ℕ) (hr : 2 ≤ r) :
    s * storage r A ^ 2 * r^r = r^r * (s * ((r+1)^2 * A^(r+1))) * A^(r-1) := by
  have he : r*2 = (r+1) + (r-1) := by omega
  rw [storage,mul_pow,← pow_mul,he,pow_add]
  ring

theorem storage_small (hr : 2 ≤ r) (hn : threshold r ≤ n)
    (small : s * loss r (width r n) < (n/(r+1))^(r+1)) :
    s * storage r (width r n)^2 * r^r < 2^rounds r n := by
  by_cases hs : s = 0
  · simp [hs]
  have hp : 0 < s := Nat.pos_of_ne_zero hs
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hb : n/(r+1) ≤ n := Nat.div_le_self _ _
  have h : s * ((r+1)^2 * width r n^(r+1)) < (n/(r+1))^(r+1) := by
    apply lt_of_le_of_lt _ small
    exact Nat.mul_le_mul_left s (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  have hw : width r n ≤ n := by
    by_contra! h'
    have hw' := Nat.pow_le_pow_left (hb.trans h'.le) (r+1)
    exact h.not_ge (hw'.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < (r+1)^2)).trans
      (Nat.le_mul_of_pos_left _ hp)))
  have hn' : 0 < n := by omega
  rw [storage_factor _ _ hr]
  apply lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul hn₂ (h.le.trans (Nat.pow_le_pow_left hb _))) (Nat.pow_le_pow_left hw _))
  calc
    n * n^(r+1) * n^(r-1) = n^(1+(r+1)+(r-1)) := by rw [pow_add n (1+(r+1)),pow_add n 1,pow_one]
    _ ≤ n^(2*(r+1)) := Nat.pow_le_pow_right hn' (by omega)
    _ < (2^n.size)^(2*(r+1)) := Nat.pow_lt_pow_left (Nat.lt_size_self n) (by omega)
    _ = 2^rounds r n := by rw [← pow_mul,rounds,Nat.mul_comm n.size]

theorem block_size {k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    n ≤ 2*k*(n/k) := by
  have h := Nat.mod_add_div n k
  have h' := Nat.mod_lt n hk
  have := Nat.le_mul_of_pos_right k (Nat.div_pos hn hk)
  rw [Nat.mul_assoc]
  omega

theorem width_le (r : ℕ) (hn : 0 < n) : width r n ≤ scale r * n.size := by
  have h := Nat.le_mul_of_pos_right r (Nat.size_pos.mpr hn)
  calc
    width r n ≤ r * (r^r * rounds r n + r*n.size) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)
    _ = scale r * n.size := by unfold rounds scale; ring

theorem loss_small (hn : threshold r ≤ n)
    (small : constant r * s * n.size^(r+1) < n^(r+1)) :
    s * loss r (width r n) < (n/(r+1))^(r+1) := by
  have hb := (max_le_iff.mp hn).1
  have hw := width_le r (show 0 < n by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := (2*(r+1))^(r+1))
  calc
    _ ≤ (2*(r+1))^(r+1) * (s * loss r (scale r * n.size)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hw _)))
    _ = constant r * s * n.size^(r+1) := by rw [constant,loss,mul_pow (scale r)]; ring
    _ < n^(r+1) := small
    _ ≤ _ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (block_size (by omega) (by omega)) _

theorem refutation (C : Circuit n s) (hr : 2 ≤ r) (hn : threshold r ≤ n)
    (small : constant r * s * n.size^(r+1) < n^(r+1)) :
    ∃ g, Test n r g ∧ Error C (r+1) g := by
  have h := loss_small hn small
  exact two_tests (u := rounds r n) C hr h (storage_small hr hn h)

theorem log_saving (c k : ℕ) : ∀ᶠ n : ℕ in atTop, c*n.size^k < n := by
  have hsize : Tendsto Nat.size atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop (2^d)] with n hn
    exact (Nat.lt_size.mpr hn).le
  have he := ((Cslib.PolynomiallyBounded.const (2*c)).mul
    (Cslib.PolynomiallyBounded.id.pow k)).eventually_lt_two_pow
  filter_upwards [hsize.eventually he,eventually_ge_atTop 1] with n hn hn'
  have hp := Nat.size_pos.mpr hn'
  have hh := Nat.lt_size.mp (Nat.sub_lt hp (by decide : 0 < 1))
  have h : 2 ^ n.size ≤ 2*n := by
    nth_rw 1 [← Nat.sub_add_cancel hp,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 hh
  rw [Nat.mul_assoc] at hn
  omega

theorem fixed_power (ℓ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ n^ℓ, ∀ C : Circuit n s,
      ∃ g, Test n (max 2 ℓ) g ∧ Error C (max 2 ℓ + 1) g := by
  let r := max 2 ℓ
  filter_upwards [eventually_ge_atTop (threshold r),log_saving (constant r) (r+1)]
    with n hn hs s h C
  have hp : 0 < n := Nat.zero_lt_of_lt hs
  refine refutation C (le_max_left _ _) hn ?_
  change constant r * s * n.size^(r+1) < n^(r+1)
  rw [Nat.mul_right_comm,pow_succ n,Nat.mul_comm (n^r)]
  exact Nat.mul_lt_mul_of_lt_of_le hs (h.trans (Nat.pow_le_pow_right hp (le_max_right _ _)))
    (by positivity)

end FeasibleLowerBounds
