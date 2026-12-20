module
public import FeasibleLowerBounds.TermEvaluation

/-! Arithmetic and bit-list conventions for the target function. The two residue tests agree on every standard assignment. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

namespace Bridge
open FeasibleLowerBounds.Internal.Restriction
open FeasibleLowerBounds.Internal.Word.BinaryWord (unary usize)
open FeasibleLowerBounds.Parity (DAG Gate)
open FeasibleLowerBounds.Internal
variable (C : DAG) (n : ℕ)
local notation "s" => C.limit n
local notation "D" => Ordered.matrix
local notation "ρ" => Raw.data n (pack C n)
local notation "T" => Prod.fst (Prod.snd (pack C n))
local notation "K" => Prod.fst (Prod.snd (Prod.snd (pack C n)))
local notation "A" => Prod.fst (Prod.snd (Prod.snd (Prod.snd (pack C n))))

theorem count (y : ℕ) : Count.total Std y n = DAG.weight n y.testBit := by
  induction n with
  | zero =>
    have h := (Count.zero_iff Std y (0 : ℕ)).mpr (fun i hi => False.elim (Nat.not_lt_zero _ ((std_lt ..).mp hi)))
    simp [DAG.weight]
    exact h
  | succ n ih =>
    unfold DAG.weight at *
    rw [Finset.range_add_one,Finset.filter_insert]
    by_cases h : y.testBit n = true
    · rw [ite_eq_left h,Finset.card_insert_of_notMem (by simp)]
      exact (Count.hit Std (X := y) (i := n) h).trans (congrArg Nat.succ ih)
    rw [ite_eq_right h]
    exact (Count.miss Std (X := y) (i := n) h).trans ih

theorem residue (y : ℕ) {a : ℕ} (ha : 2 ≤ a) :
    Flip.divisible Std n (Count.total Std y n) a ↔ DAG.modTest a n y.testBit = true := by
  let k := DAG.weight n y.testBit
  have hk : k ≤ n := by unfold k; erw [← count]; exact Count.bounded Std y n
  have he : Link.coord Std a (k/a) (k%a) = k := by
    change (k/a)*a+k%a = k
    rw [Nat.mul_comm,Nat.div_add_mod]
  have hd := (Digit.decode Std (n+2) a (i := k/a) (j := k%a)
    ((std_lt ..).mpr (by have := Nat.div_le_self k a; omega))
    ((std_lt ..).mpr (Nat.mod_lt k (by omega)))).2
  erw [he] at hd
  unfold Flip.divisible DAG.modTest
  erw [count,literal,hd,decide_eq_true_eq]
  rfl

theorem target (y : ℕ) {a : ℕ} (ha : 2 ≤ a) (invert : Bool) :
    (if invert then ¬Flip.divisible Std n (Count.total Std y n) a
      else Flip.divisible Std n (Count.total Std y n) a) ↔
    DAG.target a n invert y.testBit = true := by
  cases invert <;> simp [DAG.target,residue n y ha]

theorem read (y : ℕ) (h : y.size ≤ n) : DAG.read (Raw.pad n y) = y.testBit := by
  funext i
  by_cases hi : i < n
  · simp [DAG.read,Raw.pad,hi]
  have ht : y.testBit i ≠ true :=
    fun e => hi (Nat.lt_of_lt_of_le ((std_lt ..).mp (Std.l1 y i e)) h)
  simp [DAG.read,Raw.pad,hi,Bool.eq_false_iff.mpr ht]

end Bridge

end
end FeasibleLowerBounds.TermTime
