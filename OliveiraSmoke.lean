import FeasibleLowerBounds.Oliveira

open FeasibleLowerBounds FeasibleLowerBounds.Internal.Oliveira
namespace OliveiraSmoke

-- One counted layer at the output, two on an unused wire.
def extra : Parity.DAG := ⟨[.any {0},.all {4}],4⟩

theorem ordered : extra.Ordered 2 := by decide

theorem shallow : extra.Depth 2 1 extra.output := by
  refine .logic (by decide) (fun _ => by simp [extra,Parity.DAG.gate]) ?_
  intro i hi
  have : i = 0 := by simpa [extra,Parity.DAG.gate,Parity.Gate.inputs] using hi
  exact .input (by omega)

example : ¬extra.AC 2 1 := by
  intro h
  have e := h.2 5 (by decide)
  cases e with
  | input hi => omega
  | neg _ he => simp [extra,Parity.DAG.gate] at he
  | logic _ _ prev =>
    have u := prev 4 (by decide)
    cases u with
    | input hi => omega
    | neg _ he => simp [extra,Parity.DAG.gate] at he

example : Cone.Valid TermTime.Std
    (TermTime.Raw.data 2 (TermTime.Bridge.pack extra 2)) 1 1 2 :=
  (Ordinary.valid_iff extra 2 ordered 1 1 2).mpr ⟨le_rfl,by decide,shallow⟩

-- Dropping the gate cap from two to one must reject the same circuit.
example : ¬Cone.Valid TermTime.Std
    (TermTime.Raw.data 2 (TermTime.Bridge.pack extra 2)) 1 0 2 := by
  rw [Ordinary.valid_iff extra 2 ordered]
  simp [extra]

-- Empty inputs must retain their neutral value through packing and expansion.
def emptyGate (op : Bool) : Ordinary.DAG 2 1 :=
  ⟨fun _ => ⟨op,∅⟩,.gate 0,by intro i p hp; simp at hp⟩

example (op : Bool) (G : ℕ) (hg : Internal.Graph.simple TermTime.Std (2 : ℕ) G) :
    (Wide.expand (emptyGate op).pack).yes (2 : ℕ) G ↔ op = true := by
  erw [Wide.correct,Ordinary.DAG.accepts_iff _ hg]
  constructor
  · rintro ⟨v,hv,h⟩
    have he := (hv 0).mp h
    simpa [emptyGate,Ordinary.Row.eval] using he
  intro h
  obtain ⟨v,hv,_⟩ := (emptyGate op).total (Ordinary.simple hg)
  exact ⟨v,hv,(hv 0).mpr (by simp [emptyGate,Ordinary.Row.eval,h])⟩

def direct : Circuit 2 0 := ⟨.empty,.edge 0 1 (by decide)⟩
example (G : ℕ) (hg : Internal.Graph.simple TermTime.Std (2 : ℕ) G) :
    (Ordinary.Chrono.board direct).yes (2 : ℕ) G ↔ Ordinary.adj 2 G 0 1 :=
  Ordinary.Chrono.output direct hg

end OliveiraSmoke
