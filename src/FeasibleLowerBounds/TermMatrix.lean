module
public import FeasibleLowerBounds.TermBinary
public import FeasibleLowerBounds.ParityNormalize
public import FeasibleLowerBounds.Constructor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization

/-! Pack the standard ordered DAG in the six inputs of the first-order theorem. Matrix membership coincides with the original fan-in relation. -/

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

theorem literal (a : ℕ) : FeasibleLowerBounds.Internal.Small.num Std a = a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [FeasibleLowerBounds.Internal.Small.succ,ih]
    rfl

theorem power (x a : ℕ) : FeasibleLowerBounds.Internal.Descent.pow Std x a = x^a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change Nat.mul (FeasibleLowerBounds.Internal.Descent.pow Std x a) x = _
    erw [ih,Nat.pow_succ]; rfl

def mask (k : ℕ) (p : ℕ → Prop) := ofBits ((List.range k).map fun i => decide (p i))

theorem member {i k : ℕ} (p : ℕ → Prop) (hi : i < k) :
    Std.bit (mask k p) i ↔ p i := by
  change (ofBits _).testBit i = true ↔ _
  rw [encode_bit,and_iff_right hi,decide_eq_true_eq]

def isNot : Gate → Prop
  | .neg _ => True
  | _ => False

def isAnd : Gate → Prop
  | .all _ => True
  | _ => False

def pack (C : DAG) (n : ℕ) : Raw.Code :=
  let s := C.limit n
  let gate := fun i => C.gate (i-(n+2))
  (C.gates.length,mask (s*s) (fun a => a%s ∈ (gate (a/s)).inputs),
    mask s (fun i => n+2 ≤ i ∧ isNot (gate i)),
    mask s (fun i => isAnd (gate i)),C.output)

variable (C : DAG) (n : ℕ)
local notation "s" => C.limit n
local notation "D" => Ordered.matrix
local notation "ρ" => Raw.data n (pack C n)
local notation "T" => Prod.fst (Prod.snd (pack C n))
local notation "K" => Prod.fst (Prod.snd (Prod.snd (pack C n)))
local notation "A" => Prod.fst (Prod.snd (Prod.snd (Prod.snd (pack C n))))

theorem width : (Ordered.width D).eval interp ρ = n := usize n
theorem gates : (Ordered.gates D).eval interp ρ = C.gates.length := usize _
theorem index : Ordered.output.eval interp ρ = C.output := usize _

theorem edge {i j : ℕ} (hi : i < s) (hj : j < s) :
    Std.bit T (Link.coord Std s i j) ↔ j ∈ (C.gate (i-(n+2))).inputs := by
  have h : i*s+j < s*s := by
    have h := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    omega
  change Std.bit (mask (s*s) _) (i*s+j) ↔ _
  rw [member _ h,Nat.mul_comm i,Nat.mul_add_div (Nat.zero_lt_of_lt hi),Nat.mul_add_mod,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
  rfl

theorem neg {i : ℕ} (hi : i < s) :
    Std.bit K i ↔ n+2 ≤ i ∧ isNot (C.gate (i-(n+2))) := member _ hi

theorem conj {i : ℕ} (hi : i < s) :
    Std.bit A i ↔ isAnd (C.gate (i-(n+2))) := member _ hi

theorem pointer {i j : ℕ} (hi : i < s) (hj : j < s) (e : C.gate (i-(n+2)) = .neg j) :
    Chain.child Std s T i = j := by
  let X := Link.row Std T s i
  have bit (a : ℕ) : Std.bit X a ↔ a = j := by
    erw [Link.entry,std_lt]
    by_cases ha : a < s
    · simp [ha,edge C n hi ha,e,Gate.inputs]
    simp [ha,show a ≠ j from fun h => ha (h ▸ hj)]
  have h : Count.total Std X s ≠ Std.zero :=
    fun h => (Count.zero_iff Std X s).mp h j ((std_lt ..).mpr hj) ((bit _).mpr rfl)
  exact (bit _).mp (Count.first_hit Std ((Count.positive_iff Std X s).mp h))

end Bridge

end
end FeasibleLowerBounds.TermTime
