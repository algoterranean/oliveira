module
public import FeasibleLowerBounds.ParityRefuter

/-! Independent validation of a complete layer. The verifier never calls a compressor or a choice algorithm. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace DAG
open Signed

/-- Only finite data cross the boundary. Both the support map and the
partial assignment outside the current active set are reconstructed. -/
structure Frame where
  logs : List Log
  keep : VSet
  bits : List Bool

namespace Frame
variable (L : Frame) (C : DAG) (n d r u : ℕ) (s : State)

def get (i : ℕ) := L.logs[i]?.getD ⟨∅,[]⟩
def preset : Bits := fun i => if i ∈ s.active then read L.bits i else s.preset i
def result := project n L.logs.length L.keep (L.preset s) L.get

def Valid : Prop :=
  L.bits.length = n ∧ L.logs.length = C.gates.length ∧ L.keep ⊆ s.active ∧
  L.keep.card = s.active.card.sqrt ∧
  ∀ i ∈ range C.gates.length,
    check r (petalsNeeded r u) (C.raw s.preset s.support n d i) (L.get i) = true ∧
    (touch (L.get i).out ∩ L.keep).card < r+1 ∧
    ∀ a ∈ (L.get i).steps, Frozen L.keep (L.preset s) a

instance : Decidable (L.Valid C n d r u s) := by unfold Valid; infer_instance

theorem sound (hr : 0 < r) (hc : C.Ordered n) (h : C.Invariant n d r s)
    (hv : L.Valid C n d r u s) :
    C.Invariant n (d+1) r (L.result n s) ∧ (L.result n s).active.card = s.active.card.sqrt := by
  obtain ⟨_,hl,hs,he,hv⟩ := hv
  refine ⟨?_,he⟩
  rw [result,hl]
  apply lift_layer hr (hs.trans h.sub) (fun i hi => (hv i hi).2.1)
  intro i hi x hx
  obtain ⟨hcheck,_,hf⟩ := hv i hi
  have ho : Extends s.active s.preset x := by
    intro j hj
    rw [hx j (fun hm => hj (hs hm))]
    simp [preset,hj]
  exact ((checked (plenty hr u) (raw_narrow h i) hcheck).exactOn x
    (fun a ha => (hf a ha).hit hx)).trans (raw_spec h hc hi x ho)

local notation "D" => C.record n d r u s
local notation "R" => Record.keep D r s
local notation "A" => Record.next D n r u s

def emit : Frame := ⟨(D).logs,R,write n (A).preset⟩

local notation "G" => emit C n d r u s

theorem get_emit (i : ℕ) (hi : i ∈ range C.gates.length) :
    (G).get i = (D).atGate i := by
  simp [get,emit,record,List.getElem?_range (mem_range.mp hi)]

theorem preset_emit (h : s.active ⊆ range n) : (G).preset s = (A).preset := by
  funext i
  by_cases hi : i ∈ s.active
  · rw [preset,ite_eq_left hi]
    exact roundtrip n (A).preset i (h hi)
  simp [preset,hi,Record.next,project,setBits]

theorem result_emit (h : s.active ⊆ range n) : (G).result n s = A := by
  rw [result,preset_emit C n d r u s h]
  have hl : (D).logs.length = C.gates.length := by simp [record]
  unfold project
  congr 1
  funext i
  change (if i < n+2 ∨ n+2+(D).logs.length ≤ i then single R i
    else touch ((G).get (i-(n+2))).out ∩ R) = _
  split
  · rfl
  · rename_i hi
    rw [get_emit _ _ _ _ _ _ _ (mem_range.mpr (by omega))]

theorem complete (hr : 0 < r) (hc : C.Ordered n) (h : C.Invariant n d r s)
    (hb : Space n C.gates.length r u s.active.card.sqrt) :
    (G).Valid C n d r u s := by
  obtain ⟨hs,hh,hsmall⟩ := retain C n d r u s hr h hc hb
  have hn := (count_logs C n d r u s hr h hc).trans_lt hb.requests
  simp only [Record.sets,List.length_append,List.length_map] at hn
  refine ⟨by simp [emit,write],by simp [emit,record],hs,hh,?_⟩
  intro i hi
  rw [get_emit _ _ _ _ _ _ i hi,preset_emit _ _ _ _ _ _ h.sub]
  have hm := (logs_mem C n d r u s _).mpr ⟨i,hi,rfl⟩
  refine ⟨verified hr (plenty hr u) (raw_narrow h i),
    hsmall _ (List.mem_append_right _ (List.mem_map_of_mem hm)),?_⟩
  intro a ha
  have ha' : a ∈ (D).steps := List.mem_flatMap.mpr ⟨_,hm,ha⟩
  exact freeze (a := s.preset) hr h.sub (Nat.le_succ _) (all_legal C n d r u s hr h)
    (fun _ ht => Nat.le_of_lt_succ (hsmall _ (List.mem_append_left _ (List.mem_map_of_mem ht))))
    ((Nat.le_add_right _ _).trans_lt hn) a ha'

end Frame
end DAG

end FeasibleLowerBounds.Parity
