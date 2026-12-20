module
public import FeasibleLowerBounds.Output
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-! Raw words. Explicit syntax checking and a total graph selector with a default for malformed inputs. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace Encoding

abbrev Word := List Bool
abbrev Address := ℕ × ℕ
abbrev Gate := Bool × Address × Address
abbrev Raw := List Gate × Address
abbrev Parsed (n : ℕ) := Σ s, Circuit n s
abbrev Prefix (n : ℕ) := Σ s, Net n s

def aEnc := encProd encUnary encUnary
def gEnc := encProd encBool (encProd aEnc aEnc)
def cEnc := encProd (encList gEnc) aEnc

def aDecoder : Decoder aEnc := Decoder.unary.pair Decoder.unary
def gDecoder : Decoder gEnc := Decoder.bool.pair (aDecoder.pair aDecoder)
def cDecoder : Decoder cEnc := gDecoder.list.pair aDecoder

def canonical (w : Word) := decide (cEnc (cDecoder.decode w) = w)

theorem canonicalFP : ComputableInPolyTime canonical encBits encBool := by
  have he : ComputableInPolyTime (fun w => cEnc (cDecoder.decode w)) encBits encBits :=
    cDecoder.computableInPolyTime.of_enc_eq fun _ => rfl
  polytime [canonical]

variable {n s : ℕ}

def put : Wire n s → Address
  | .zero => (0,0)
  | .one => (1,0)
  | .gate i => (2,i.val)
  | .edge i j _ => (i.val+3,j.val)

def get (n s : ℕ) : Address → Option (Wire n s)
  | (0,0) => some .zero
  | (1,0) => some .one
  | (2,i) => if h : i < s then some (.gate ⟨i,h⟩) else none
  | (i+3,j) => if h : i < n ∧ j < n ∧ i ≠ j then
      some (.edge ⟨i,h.1⟩ ⟨j,h.2.1⟩ (fun e => h.2.2 (congrArg Fin.val e)))
    else none
  | _ => none

@[simp] theorem get_put (w : Wire n s) : get n s (put w) = some w := by
  cases w with
  | zero | one => rfl
  | gate i => simp [get,put]
  | edge i j h => simp [get,put,show i.val ≠ j.val from fun e => h (Fin.ext e)]

theorem put_get {w : Wire n s} {a : Address} (h : get n s a = some w) : put w = a := by
  unfold get at h
  split at h <;> (try split at h) <;> simp_all <;> subst w <;> rfl

def kind : Op → Bool
  | .join => false
  | .meet => true

def op (b : Bool) := if b then Op.meet else Op.join

def gates : {s : ℕ} → Net n s → List Gate
  | _, .empty => []
  | _, .push c o x y => (kind o,put x,put y) :: gates c

theorem gate_length (c : Net n s) : (gates c).length = s := by
  induction c <;> simp_all [gates]

def parseGates (n : ℕ) : List Gate → Option (Prefix n)
  | [] => some ⟨0,.empty⟩
  | (b,i,j) :: l => do
    let ⟨s,c⟩ ← parseGates n l
    let x ← get n s i
    let y ← get n s j
    return ⟨s+1,c.push (op b) x y⟩

theorem gates_read (c : Net n s) : parseGates n (gates c) = some ⟨s,c⟩ := by
  induction c with
  | empty => rfl
  | push c o x y ih =>
    cases o <;> simp [gates,parseGates,ih,op,kind]

def write (C : Circuit n s) := cEnc (gates C.net,put C.out)

def read (n : ℕ) (w : Word) : Option (Parsed n) := do
  if !canonical w then none else
    let p := cDecoder.decode w
    let ⟨s,c⟩ ← parseGates n p.1
    let v ← get n s p.2
    return ⟨s,⟨c,v⟩⟩

theorem read_write (C : Circuit n s) : read n (write C) = some ⟨s,C⟩ := by
  simp [read,write,canonical,Decoder.decode_enc,gates_read]

def run (k : ℕ) (hk : 3 ≤ k) (z w : Word) : Answer :=
  match read z.length w with
  | none => .clique ∅
  | some ⟨_,C⟩ => R k hk z C

def output (k : ℕ) (hk : 3 ≤ k) (z w : Word) :=
  (matrix z.length (run k hk z w)).flatten

theorem output_length (k : ℕ) (hk : 3 ≤ k) (z w : Word) :
    (output k hk z w).length = z.length*z.length := by
  simp [output,matrix,List.length_flatten,Function.comp_def]

theorem malformed (k : ℕ) (hk : 3 ≤ k) (z w : Word) (h : read z.length w = none) :
    ∀ i j, (run k hk z w).edge i j = false := by
  intro i j
  simp [run,h,Answer.edge]

theorem encoded_correct (k : ℕ) (hk : 3 ≤ k) (z w : Word) (C : Circuit z.length s)
    (ok : read z.length w = some ⟨s,C⟩) (hn : threshold (k-1) ≤ z.length)
    (small : constant (k-1) * s * z.length.size^k < z.length^k) :
    Test z.length (k-1) (run k hk z w).graph ∧ Error C k (run k hk z w).graph := by
  rw [run,ok]
  exact deterministic k hk z C hn small

end Encoding
end FeasibleLowerBounds
