module
public import FeasibleLowerBounds.TermTime

/-! The actual refuter term on two arbitrary binary words. The input decoder is total and padding writes exactly n assignment bits. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

namespace Raw
open FeasibleLowerBounds.Internal.Restriction
open FeasibleLowerBounds.Internal.Word.BinaryWord (unary usize)

abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Bits := List Bool
abbrev Input := Bits × Bits
def code : Code ↪ Bits := encProd encUnary (encProd encNat (encProd encNat (encProd encNat encUnary)))
def decoder : Decoder code :=
  Decoder.unary.pair (Decoder.nat.pair (Decoder.nat.pair (Decoder.nat.pair Decoder.unary)))
def input := encProd encBits encBits

def data (n : ℕ) (c : Code) : Data Ordered.Six :=
  ScopedEnv.cons (unary n) (ScopedEnv.cons (unary c.1) (ScopedEnv.cons c.2.1
    (ScopedEnv.cons c.2.2.1 (ScopedEnv.cons c.2.2.2.1 (ScopedEnv.cons (unary c.2.2.2.2) ScopedEnv.empty)))))

def read (x : Input) := data x.1.length (decoder.decode x.2)
def pad (n y : ℕ) := (List.range n).map y.testBit

def output (t : LFPStrTerm Ordered.Six) (x : Input) :=
  pad x.1.length (t.eval interp (read x))

theorem unaryFP {n : α → ℕ} (h : Small enc n) : Word enc (fun x => unary (n x)) :=
  binary_sub' (binary_two_pow.comp h) (.const 1)

theorem feasible : Feasible input read := by
  have hn := unaryFP (length_bits.comp (fst encBits encBits))
  have hc := decoder.computableInPolyTime.comp (snd encBits encBits)
  unfold code at hc
  have h : Feasible input (Γ := []) (fun _ => ScopedEnv.empty) := by
    constructor <;> intro i <;> cases i
  exact (((((h.consS (unaryFP hc.snd'.snd'.snd'.snd')).consS hc.snd'.snd'.snd'.fst').consS
    hc.snd'.snd'.fst').consS hc.snd'.fst').consS (unaryFP hc.fst')).consS hn

theorem padFP {n y : α → ℕ} (hn : Small enc n) (hy : Word enc y) :
    ComputableInPolyTime (fun x => pad (n x) (y x)) enc encBits :=
  listToBits.comp (hn.unary_range'.mapWithInput (f := fun x i => (y x).testBit i)
    (binary_testBit (hy.comp (fst enc encUnary)) (snd enc encUnary)))

theorem outputFP (t : LFPStrTerm Ordered.Six) :
    ComputableInPolyTime (output t) input encBits :=
  padFP (length_bits.comp (fst encBits encBits)) (string t feasible)

theorem length (t : LFPStrTerm Ordered.Six) (x : Input) : (output t x).length = x.1.length := by
  simp [output,pad]

theorem pad_eq {n y : ℕ} (h : y.size ≤ n) : ofBits (pad n y) = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,pad,encode_bit]
  exact and_iff_right_of_imp fun hi => Nat.lt_of_lt_of_le ((std_lt ..).mp (Std.l1 y i hi)) h

def term (d ℓ a : ℕ) (invert : Bool) :=
  Ordered.matrix.answer Ordered.output d ℓ a invert

def refute (d ℓ a : ℕ) (invert : Bool) := output (term d ℓ a invert)

theorem refuteFP (d ℓ a : ℕ) (invert : Bool) :
    ComputableInPolyTime (refute d ℓ a invert) input encBits := outputFP _

theorem decode (t : LFPStrTerm Ordered.Six) (z : Bits) (c : Code) :
    output t (z,code c) = pad z.length (t.eval interp (data z.length c)) := by
  simp only [output,read,decoder.decode_enc]

end Raw

end
end FeasibleLowerBounds.TermTime
