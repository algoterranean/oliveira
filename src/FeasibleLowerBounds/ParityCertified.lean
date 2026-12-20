module
public import FeasibleLowerBounds.ParityLengths

/-! The standard-model refuter with binary input, output, independent verification and explicit size bounds. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace Binary
open DAG

/-- Assignment first, serialized justification second. Invalid requests
receive an all-zero assignment and the empty string. -/
def construct (d ℓ q : ℕ) (flip : Bool) (z c : BitString) : BitString × BitString :=
  let zero := (List.replicate z.length false,[])
  match strict Codec.circuit c with
  | none => zero
  | some G =>
    if G.Valid z.length d ∧ G.gates.length ≤ z.length^ℓ ∧ 2 ≤ q then
      let t := Trace.produce G d q flip z ℓ
      (t.bits,Codec.trace.put t)
    else zero

theorem malformed {d ℓ q : ℕ} {flip : Bool} {z c : BitString}
    (h : ¬∃ G, Codec.circuit.put G = c ∧ G.Valid z.length d ∧ G.gates.length ≤ z.length^ℓ ∧ 2 ≤ q) :
    construct d ℓ q flip z c = (List.replicate z.length false,[]) := by
  unfold construct
  dsimp only
  split
  · rfl
  rename_i G hg
  exact ite_eq_right (fun he => h ⟨G,(strict_iff ..).mp hg,he⟩)

theorem certified (d ℓ q : ℕ) (flip : Bool) (hq : 2 ≤ q) :
    ∃ N : ℕ, ∀ z : BitString, N ≤ z.length → ∀ G : DAG, G.Valid z.length d →
      G.gates.length ≤ z.length^ℓ →
      let n := z.length
      let r := rank d ℓ
      let c := Codec.circuit.put G
      let out := construct d ℓ q flip z c
      c.length ≤ Size.circuitCap ℓ n ∧ out.2.length ≤ Size.traceCap d ℓ r n ∧
      out.1.length = n ∧ G.eval n (read out.1) ≠ target q n flip (read out.1) ∧
      check n r (DAG.rounds ℓ n) d q flip c out.2 = true := by
  obtain ⟨N,hN⟩ := Trace.accepted d q flip ℓ hq
  refine ⟨N,fun z hz G hc hs => ?_⟩
  have ha := hN z hz G hc hs
  have he := Trace.verified _ _ _ _ _ _ _ ha
  have hw := Size.trace_le (L := Trace.produce G d q flip z ℓ) hs ha
  have h : G.Valid z.length d ∧ G.gates.length ≤ z.length^ℓ ∧ 2 ≤ q := ⟨hc,hs,hq⟩
  simp only [construct,check,strict,Codec.cancel,Option.bind,ite_eq_left h,ite_true]
  exact ⟨Size.circuit_le hc.1 hs,hw,he.1,he.2,ha⟩

end Binary

end FeasibleLowerBounds.Parity
