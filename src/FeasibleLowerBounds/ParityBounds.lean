module
public import FeasibleLowerBounds.ParityLayer
public import FeasibleLowerBounds.Bounds

/-! §4.1 and §6.2. Constants are fixed outside the input. Thresholds follow from length domination and exact square-root inequalities. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace DAG
open Filter Cslib

def roots (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => (roots n j).sqrt

def exponent (ℓ : ℕ) := 2 * max 1 ℓ + 5
def cut (d ℓ : ℕ) := 2^d * (exponent ℓ + 2)
def rank (d ℓ : ℕ) := cut d ℓ - 1
def rounds (ℓ n : ℕ) := (exponent ℓ + 1) * n.size

theorem cut_spec (d ℓ : ℕ) : 0 < rank d ℓ ∧ rank d ℓ + 1 = cut d ℓ := by
  have h := Nat.le_mul_of_pos_left (exponent ℓ + 2) (by positivity : 0 < 2^d)
  unfold rank cut
  omega

theorem roots_iff (n d x : ℕ) : x ≤ roots n d ↔ x^(2^d) ≤ n := by
  induction d generalizing x with
  | zero => simp [roots]
  | succ j ih =>
    rw [roots,Nat.le_sqrt,ih,pow_succ,Nat.mul_comm (2^j),pow_mul,sq]

theorem roots_anti (n : ℕ) {i d : ℕ} (h : i ≤ d) : roots n d ≤ roots n i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (Nat.sqrt_le_self _).trans ih

theorem root_upper {n d b : ℕ} (hb : 0 < b) (h : roots n d ≤ b) :
    n ≤ 2^(2^d) * b^(2^d) := by
  rw [← mul_pow]
  apply le_of_lt
  exact Nat.lt_of_not_ge fun he => by
    have := (roots_iff _ _ _).mpr he
    omega

theorem log_bound {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ n : ℕ in atTop, f n.size < n := by
  have hsize : Tendsto Nat.size atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop (2^d)] with n hn
    exact (Nat.lt_size.mpr hn).le
  have he := ((PolynomiallyBounded.const 2).mul hf).eventually_lt_two_pow
  filter_upwards [hsize.eventually he,eventually_ge_atTop 1] with n hn hn'
  have hp := Nat.size_pos.mpr hn'
  have hh := Nat.lt_size.mp (Nat.sub_lt hp (by decide : 0 < 1))
  have h : 2 ^ n.size ≤ 2*n := by
    nth_rw 1 [← Nat.sub_add_cancel hp,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 hh
  omega

theorem poly_support (r k : ℕ) :
    PolynomiallyBounded (fun L => supportBound r ((k+1)*L)) := by
  have p := (((PolynomiallyBounded.const (2^r)).mul
    ((PolynomiallyBounded.const (k+1)).mul PolynomiallyBounded.id)).add
      (PolynomiallyBounded.const r)).add (PolynomiallyBounded.const 1)
  exact (((PolynomiallyBounded.const (r+1)).mul
    (((PolynomiallyBounded.const (2*r)).mul p).pow r)).mul
      (PolynomiallyBounded.const r)).add (p.mul (PolynomiallyBounded.const r))

theorem volume_le (r ℓ n s : ℕ) (hn : 4*2^r+1 ≤ n) (hs : s ≤ n^ℓ) :
    volume n s r ≤ n^(exponent ℓ) := by
  let a := max 1 ℓ
  let v := n^a
  have hn' : 0 < n := by omega
  have hv : n ≤ v := by simpa [v] using Nat.pow_le_pow_right hn' (le_max_left 1 ℓ)
  have ht : s ≤ v := hs.trans (Nat.pow_le_pow_right hn' (le_max_right 1 ℓ))
  have hw : 2 ≤ n := by
    have : 0 < 2^r := by positivity
    omega
  have hl : n+2+s ≤ 4*v := by omega
  calc
    volume n s r ≤ v*((4*v)*2^r) + v*v := Nat.add_le_add
      (Nat.mul_le_mul ht (Nat.mul_le_mul_right _ hl))
      (ht.trans (Nat.le_mul_of_pos_right _ (by omega)))
    _ = (4*2^r+1)*(v*v) := by ring
    _ ≤ n*(v*v) := Nat.mul_le_mul_right _ hn
    _ = n^(1+(a+a)) := by rw [pow_add,pow_add,pow_one]
    _ ≤ n^(exponent ℓ) := Nat.pow_le_pow_right hn' (by unfold exponent a; omega)

theorem size_condition {r d ℓ n b s : ℕ} (hr : r+1 = cut d ℓ)
    (hb : 0 < b) (hh : roots n d ≤ b)
    (hv : volume n s r ≤ n^exponent ℓ) (hn : 0 < n)
    (hsmall : (2^(2^d))^(exponent ℓ+2)*supportBound r (rounds ℓ n)^(r+1) < n) :
    Space n s r (rounds ℓ n) b := by
  let K := exponent ℓ
  let A := (2^(2^d))^(K+2)
  let B := supportBound r (rounds ℓ n)^(r+1)
  refine ⟨hb,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := A)
    calc
      A * (volume n s r * B) = volume n s r * (A*B) := by ring
      _ ≤ n^K * (A*B) := Nat.mul_le_mul_right _ hv
      _ < n^K*n := Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
      _ ≤ n^(K+2) := by rw [← pow_succ]; exact Nat.pow_le_pow_right hn (by omega)
      _ ≤ (2^(2^d) * b^(2^d))^(K+2) := Nat.pow_le_pow_left (root_upper hb hh) _
      _ = A*b^(r+1) := by rw [mul_pow,← pow_mul b,hr]; rfl
  · apply hv.trans_lt
    rw [rounds,Nat.mul_comm,pow_mul]
    exact (Nat.pow_le_pow_right hn (by omega : exponent ℓ ≤ exponent ℓ+1)).trans_lt
      (Nat.pow_lt_pow_left (Nat.lt_size_self n) (by omega))

/-- One threshold works for every layer and every circuit under the gate cap.
The spare parameter allows q−1 additional coordinates for a fixed modulus. -/
theorem eventually_space (d ℓ q : ℕ) :
    ∀ᶠ n : ℕ in atTop, rank d ℓ + q ≤ roots n d ∧
      ∀ s ≤ n^ℓ, ∀ j < d, Space n s (rank d ℓ) (rounds ℓ n) (roots n (j+1)) := by
  let r := rank d ℓ
  let K := exponent ℓ
  have h := log_bound ((PolynomiallyBounded.const ((2^(2^d))^(K+2))).mul
    ((poly_support r K).pow (r+1)))
  filter_upwards [h,eventually_ge_atTop ((r+q)^(2^d)),eventually_ge_atTop (4*2^r+1)]
    with n hs hr hn
  have hh := (roots_iff n d (r+q)).mpr hr
  refine ⟨hh,fun s hsize j hj => ?_⟩
  have hk : 0 < r := (cut_spec d ℓ).1
  have hb : roots n d ≤ roots n (j+1) := roots_anti n hj
  exact size_condition (b := roots n (j+1)) (cut_spec d ℓ).2 (by omega) hb (volume_le r ℓ n s hn hsize)
    (by omega) hs

end DAG

end FeasibleLowerBounds.Parity
