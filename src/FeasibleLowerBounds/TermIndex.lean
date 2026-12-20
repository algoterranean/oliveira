module
public import FeasibleLowerBounds.NamedRefuter

/-! Identify the tagged number sort in the ordinary one-sorted presentation with the natural numbers used for machine-time verification. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime.Agreement
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal FeasibleLowerBounds.Internal.Word FeasibleLowerBounds.Internal.Word.Bootstrap
open FeasibleLowerBounds.Internal.Restriction
open BinaryWord (unary usize)
noncomputable section
variable {Γ Δ : List Sort2}
abbrev B := Ordinary.model.internal
local notation "E" => B.toLFPInterp

def diff (x y : ℕ) := Ordinary.model.difference.sub x y

theorem diff_eq (x y : ℕ) : diff x y = x-y := by
  have h (z : ℕ) : diff x y ≤ z ↔ x ≤ z + y :=
    @OrderedSub.tsub_le_iff_right ℕ _ _ Ordinary.model.difference Ordinary.model.ordered x y z
  apply Nat.le_antisymm
  · exact (h _).mpr (by omega)
  have := (h _).mp le_rfl
  omega

def raw (i : B.Num) : ℕ := (show Ordinary.model.words.Index from i).val
def idx (i : B.Num) : ℕ := (raw i).size

theorem canonical (i : B.Num) : unary (idx i) = raw i := by
  have h := (show Ordinary.model.words.Index from i).property
  change diff (2 ^ ((raw i).size * (1 : ℕ).size)) 1 = raw i at h
  simpa [diff_eq,unary,idx] using h

theorem injective : Function.Injective idx := by
  intro i j h
  have he : raw i = raw j := (canonical i).symm.trans ((congrArg unary h).trans (canonical j))
  exact Subtype.ext he

theorem zero : idx B.zero = 0 := rfl
theorem one : idx B.one = 1 := rfl

theorem add (i j : B.Num) : idx (B.add i j) = idx i + idx j := by
  change (diff (2^((raw i).size*(1 : ℕ).size)*2^((raw j).size*(1 : ℕ).size)) 1).size = _
  simpa [diff_eq,unary,idx,Nat.pow_add] using usize (idx i+idx j)

theorem mul (i j : B.Num) : idx (B.mul i j) = idx i * idx j := by
  change (diff (2^(idx i*idx j)) 1).size = _
  rw [diff_eq]
  exact usize _

theorem pred (i : B.Num) : idx (B.pd i) = idx i - 1 := by
  change (raw i / 2).size = idx i - 1
  rw [← canonical i]
  cases idx i with
  | zero => rfl
  | succ n => rw [BinaryWord.half,usize]; rfl

theorem len (x : ℕ) : idx (B.len x) = x.size := by
  change (diff (2^(x.size*(1 : ℕ).size)) 1).size = x.size
  simpa [diff_eq,unary] using usize x.size

theorem le (i j : B.Num) : B.le i j ↔ idx i ≤ idx j := Iff.rfl
theorem lt (i j : B.Num) : B.lt i j ↔ idx i < idx j := by
  exact ⟨fun h => Nat.lt_of_le_of_ne h.1 (fun e => h.2 (injective e)),
    fun h => ⟨h.le,fun e => h.ne (congrArg idx e)⟩⟩

def atN (n : ℕ) := Internal.Small.num B n
theorem index (n : ℕ) : idx (atN n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change idx (B.add (atN n) B.one) = _
    rw [add,ih,one]

theorem bit (x : ℕ) (i : B.Num) : B.bit x i ↔ x.testBit (idx i) = true := by
  change x / 2 ^ idx i = 2 * (x / 2 ^ (idx i + 1)) + 1 ↔ _
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.pow_succ,← Nat.div_div_eq_div_mul]
  omega

theorem entry (x : ℕ) (n : ℕ) : B.bit x (atN n) ↔ x.testBit n = true := by rw [bit,index]

end
end FeasibleLowerBounds.TermTime.Agreement
