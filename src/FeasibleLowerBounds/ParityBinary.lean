module
public import FeasibleLowerBounds.ParityTrace

/-! Self-delimiting binary data for shared gates and whole refutation traces. Counts and wire numbers are unary. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

open Signed
namespace Binary

abbrev BitString := List Bool

structure Codec (α : Type) where
  put : α → BitString
  get : BitString → Option (α × BitString)
  law : ∀ x t, get (put x ++ t) = some (x,t)

namespace Codec
variable {α β : Type}

def decode (c : Codec α) (s : BitString) : Option α := match c.get s with
  | some (x,[]) => some x
  | _ => none

@[simp] theorem cancel (c : Codec α) (x : α) : c.decode (c.put x) = some x := by
  have h := c.law x []
  rw [List.append_nil] at h
  simp [decode,h]

theorem injective (c : Codec α) : Function.Injective c.put :=
  fun x y h => Option.some.inj (by rw [← c.cancel x,← c.cancel y,h])

def adapt (c : Codec β) (send : α → β) (read : β → α)
    (h : ∀ x, read (send x) = x) : Codec α where
  put x := c.put (send x)
  get s := (c.get s).map fun p => (read p.1,p.2)
  law x t := by simp [c.law,h]

def prod (a : Codec α) (b : Codec β) : Codec (α × β) where
  put p := a.put p.1 ++ b.put p.2
  get s := (a.get s).bind fun p => (b.get p.2).map fun q => ((p.1,q.1),q.2)
  law x t := by simp [List.append_assoc,a.law,b.law]

def bit : Codec Bool where
  put b := [b]
  get
    | [] => none
    | b::s => some (b,s)
  law _ _ := rfl

def unary : ℕ → BitString
  | 0 => [false]
  | n+1 => true :: unary n

def parse : BitString → Option (ℕ × BitString)
  | [] => none
  | false::s => some (0,s)
  | true::s => (parse s).map fun p => (p.1+1,p.2)

def number : Codec ℕ where
  put := unary
  get := parse
  law n t := by
    induction n with
    | zero => rfl
    | succ n ih => simp [unary,parse,ih]

def take (c : Codec α) : ℕ → BitString → Option (List α × BitString)
  | 0, t => some ([],t)
  | n+1, t => (c.get t).bind fun p => (take c n p.2).map fun q => (p.1::q.1,q.2)

def list (c : Codec α) : Codec (List α) where
  put l := number.put l.length ++ l.flatMap c.put
  get t := (number.get t).bind fun p => take c p.1 p.2
  law l t := by
    simp only [List.append_assoc,number.law,Option.bind]
    induction l with
    | nil => rfl
    | cons x l ih => simp [take,List.append_assoc,c.law,ih]

def set : Codec VSet := number.list.adapt ordered List.toFinset (by
  intro S; ext; simp [ordered])

def family : Codec Family := set.list.adapt rows List.toFinset (by
  intro F; ext; simp [rows])

def step : Codec Step := (set.prod family).adapt (fun s => (s.key,s.group))
  (fun p => ⟨p.1,p.2⟩) (fun _ => rfl)
def log : Codec Log := (family.prod step.list).adapt (fun l => (l.out,l.steps))
  (fun p => ⟨p.1,p.2⟩) (fun _ => rfl)
def frame : Codec DAG.Frame := (log.list.prod (set.prod bit.list)).adapt
  (fun f => (f.logs,f.keep,f.bits)) (fun p => ⟨p.1,p.2.1,p.2.2⟩) (fun _ => rfl)
def trace : Codec DAG.Trace.Certificate := (frame.list.prod bit.list).adapt
  (fun s => (s.layers,s.bits)) (fun p => ⟨p.1,p.2⟩) (fun _ => rfl)

def gate : Codec Gate where
  put
    | .any S => false::false::set.put S
    | .all S => false::true::set.put S
    | .neg i => true::number.put i
  get
    | false::false::s => (set.get s).map fun p => (.any p.1,p.2)
    | false::true::s => (set.get s).map fun p => (.all p.1,p.2)
    | true::s => (number.get s).map fun p => (.neg p.1,p.2)
    | _ => none
  law g t := by cases g <;> simp [set.law,number.law]

def circuit : Codec DAG := (gate.list.prod number).adapt (fun C => (C.gates,C.output))
  (fun p => ⟨p.1,p.2⟩) (fun _ => rfl)

end Codec
/-- Parse the whole input. Requiring re-encoding excludes duplicates and
noncanonical orderings as well as malformed lists and trailing junk. -/
def strict {α : Type} (c : Codec α) (s : BitString) : Option α :=
  (c.decode s).bind fun x => if c.put x = s then some x else none

@[simp] theorem strict_iff {α : Type} (c : Codec α) (s : BitString) (x : α) :
    strict c s = some x ↔ c.put x = s := by
  constructor
  · intro h
    obtain ⟨y,_,he⟩ := Option.bind_eq_some_iff.mp h
    split at he
    · cases Option.some.inj he
      assumption
    contradiction
  · rintro rfl
    simp [strict]

def check (n r u d q : ℕ) (flip : Bool) (c t : BitString) :=
  match strict Codec.circuit c, strict Codec.trace t with
  | some G, some L => DAG.Trace.verify G n r u d q flip L.layers L.bits
  | _, _ => false

theorem sound {n r u d q : ℕ} {flip : Bool} {c t : BitString}
    (h : check n r u d q flip c t = true) :
    ∃ G L, Codec.circuit.put G = c ∧ Codec.trace.put L = t ∧ L.bits.length = n ∧
      G.eval n (DAG.read L.bits) ≠ DAG.target q n flip (DAG.read L.bits) := by
  unfold check at h
  split at h
  · rename_i G L hc ht
    exact ⟨G,L,(strict_iff ..).mp hc,(strict_iff ..).mp ht,DAG.Trace.verified _ _ _ _ _ _ _ h⟩
  contradiction

theorem complete (d ℓ q : ℕ) (flip : Bool) (hq : 2 ≤ q) :
    ∃ N : ℕ, ∀ z : BitString, N ≤ z.length → ∀ G : DAG, G.Valid z.length d →
      G.gates.length ≤ z.length^ℓ →
      check z.length (DAG.rank d ℓ) (DAG.rounds ℓ z.length) d q flip (Codec.circuit.put G)
        (Codec.trace.put (DAG.Trace.produce G d q flip z ℓ)) = true := by
  obtain ⟨N,hN⟩ := DAG.Trace.accepted d q flip ℓ hq
  refine ⟨N,fun z hz G hc hs => ?_⟩
  simpa [check,strict] using hN z hz G hc hs

end Binary

end FeasibleLowerBounds.Parity
