module
public import FeasibleLowerBounds.ParityCircuit
public import Mathlib.Data.Nat.Sqrt

/-! §3.2–3.3. A single restriction for all gates at each depth. The two scores are computed on the complete list of logs. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

open Signed
namespace DAG

def petalsNeeded (r u : ℕ) := 2^r*u+r+1
def supportBound (r u : ℕ) :=
  let P := petalsNeeded r u
  storage r (2*r*P)*r + P*r

def volume (n s r : ℕ) := s*((n+2+s)*2^r)+s

structure Space (n s r u b : ℕ) : Prop where
  positive : 0 < b
  sparse : volume n s r * supportBound r u ^ (r+1) < b^(r+1)
  requests : volume n s r < 2^u

structure Record where
  logs : List Log
  atGate : ℕ → Log

def record (C : DAG) (n d r u : ℕ) (s : State) : Record :=
  let f := fun j => Signed.compress r (petalsNeeded r u) (C.raw s.preset s.support n d j)
  ⟨(List.range C.gates.length).map f,f⟩

def Record.steps (D : Record) := D.logs.flatMap (·.steps)
def Record.sets (D : Record) := D.steps.map petals ++ D.logs.map (fun l => touch l.out)
def Record.keep (D : Record) (r : ℕ) (s : State) :=
  Blocks.free s.active s.active.card.sqrt (r+1) D.sets

def project (n len : ℕ) (R : VSet) (a : Bits) (f : ℕ → Log) : State :=
  ⟨R,a,fun i => if i < n+2 ∨ n+2+len ≤ i then single R i else touch (f (i-(n+2))).out ∩ R⟩

def Record.next (D : Record) (n r u : ℕ) (s : State) : State :=
  let R := D.keep r s
  project n D.logs.length R (setBits n r u s.active R D.steps s.preset) D.atGate

variable {C : DAG} {n d r u j : ℕ} {s : State}

theorem lift_layer {f : ℕ → Log} {R : VSet} {a : Bits}
    (hr : 0 < r) (hs : R ⊆ range n)
    (hsmall : ∀ i ∈ range C.gates.length, (touch (f i).out ∩ R).card < r+1)
    (exactGate : ∀ i ∈ range C.gates.length, ∀ x, Extends R a x →
      (accepts x (f i).out ↔ ∃ j ∈ (C.gate i).inputs, C.val n d j x = (C.gate i).polarity)) :
    C.Invariant n (d+1) r (project n C.gates.length R a f) := by
  refine ⟨hs,?_,?_,?_⟩
  · intro i
    dsimp only [project]
    split <;> exact inter_subset_right
  · intro i
    dsimp only [project]
    split
    · exact (single_le _ i).trans hr
    rename_i hh'
    have hmem : i-(n+2) ∈ range C.gates.length := mem_range.mpr (by omega)
    exact Nat.le_of_lt_succ (hsmall _ hmem)
  · intro i hi
    unfold limit at hi
    by_cases hv : i < n+2
    · simp only [project,hv,true_or,ite_true,val]
      exact single_local _ _ _ _
    let j := i-(n+2)
    have hj : j ∈ range C.gates.length := mem_range.mpr (by unfold j; omega)
    intro x y hx hy he
    have hw : Agree (touch (f j).out ∩ R) x y := by
      simpa only [project,ite_eq_right (show ¬(i < n+2 ∨ n+2+C.gates.length ≤ i)
        from by omega)] using he
    have e := (exactGate j hj x hx).symm.trans
      ((congr_dnf hx hy hw).trans (exactGate j hj y hy))
    rw [val,val,ite_eq_right hv,ite_eq_right hv]
    unfold Gate.eval
    congr 2
    exact propext e

theorem plenty (hr : 0 < r) (u : ℕ) : 2 ≤ petalsNeeded r u := by
  unfold petalsNeeded
  omega

theorem logs_mem (C : DAG) (n d r u : ℕ) (s : State) (l : Log) :
    l ∈ (C.record n d r u s).logs ↔
    ∃ i ∈ range C.gates.length, (C.record n d r u s).atGate i = l := by
  simp [record]

theorem flat_bound {α β : Type} (l : List α) (f : α → List β) (b : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ hx => h _ (.tail _ hx))) (h _ (.head _))

section
variable (C n d r u s)
local notation "D" => record C n d r u s
local notation "P" => petalsNeeded r u

theorem gate_log (hr : 0 < r) (h : C.Invariant n d r s) (i : ℕ) :
    Correct s.active r P (C.raw s.preset s.support n d i) ((D).atGate i) :=
  correct hr (plenty hr u) (raw_narrow h i)

theorem all_legal (hr : 0 < r) (h : C.Invariant n d r s) :
    ∀ a ∈ (D).steps, Signed.Legal s.active r P a := by
  intro a ha
  obtain ⟨l,hl,he⟩ := List.mem_flatMap.mp ha
  obtain ⟨i,_,rfl⟩ := (logs_mem _ _ _ _ _ _ _).mp hl
  exact (gate_log C n d r u s hr h i).valid a he

theorem count_logs (hr : 0 < r) (h : C.Invariant n d r s) (hc : C.Ordered n) :
    (D).sets.length ≤ volume n C.gates.length r := by
  have hl : (D).logs.length = C.gates.length := by simp [record]
  simp only [Record.sets,List.length_append,List.length_map,Record.steps,volume,hl]
  apply Nat.add_le_add_right
  rw [← hl]
  apply flat_bound
  intro l hmem
  obtain ⟨i,hi,rfl⟩ := (logs_mem _ _ _ _ _ _ _).mp hmem
  rw [hl]
  exact (Nat.le_add_right _ _).trans ((gate_log C n d r u s hr h i).length.trans (raw_card h hc hi))

theorem set_bound (hr : 0 < r) (h : C.Invariant n d r s) :
    ∀ S ∈ (D).sets, S.card ≤ supportBound r u := by
  intro S hm
  rcases List.mem_append.mp hm with hm|hm
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact (petal_bound (all_legal C n d r u s hr h a ha)).trans (Nat.le_add_left _ _)
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,_,rfl⟩ := (logs_mem _ _ _ _ _ _ _).mp hl
    have g := gate_log C n d r u s hr h i
    have hp : 0 < P := by have := plenty hr u; omega
    exact (touch_le g.narrow).trans ((Nat.mul_le_mul_right r
      (store g.narrow g.links (by positivity))).trans (Nat.le_add_right _ _))

local notation "R" => Record.keep D r s
local notation "B" => Space n C.gates.length r u s.active.card.sqrt
local notation "N" => Record.next D n r u s

theorem retain (hr : 0 < r) (h : C.Invariant n d r s) (hc : C.Ordered n) (hb : B) :
    R ⊆ s.active ∧ (R).card = s.active.card.sqrt ∧
      ∀ S ∈ (D).sets, (S ∩ R).card < r+1 := by
  apply Blocks.select (Nat.sqrt_le _) hb.positive
  apply lt_of_le_of_lt _ hb.sparse
  have hl := count_logs C n d r u s hr h hc
  let f := fun S : VSet => S.card.choose (r+1)
  have e := List.sum_le_length_nsmul ((D).sets.map f) (supportBound r u ^ (r+1)) (by
    intro v hv
    obtain ⟨S,hm,rfl⟩ := List.mem_map.mp hv
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (set_bound C n d r u s hr h _ hm) _))
  rw [List.length_map,nsmul_eq_mul, Nat.cast_id] at e
  exact e.trans (Nat.mul_le_mul_right _ hl)

theorem realized (hr : 0 < r) (h : C.Invariant n d r s) (hc : C.Ordered n) (hb : B)
    (x : Bits) (hx : Extends R (N).preset x) :
    Extends s.active s.preset x ∧ ∀ a ∈ (D).steps, hit x a := by
  obtain ⟨hs,_,he⟩ := retain C n d r u s hr h hc hb
  have hn := (count_logs C n d r u s hr h hc).trans_lt hb.requests
  apply preserve hr h.sub hs (Nat.le_succ _) (all_legal C n d r u s hr h) _ _ hx
  · intro a ha
    exact Nat.le_of_lt_succ (he _ (List.mem_append_left _ (List.mem_map_of_mem ha)))
  · simp only [Record.sets,List.length_append,List.length_map] at hn
    exact (Nat.le_add_right _ _).trans_lt hn

theorem at_gate (hr : 0 < r) (h : C.Invariant n d r s) (hc : C.Ordered n) (hb : B)
    (i : ℕ) (hi : i ∈ range C.gates.length) (x : Bits) (hx : Extends R (N).preset x) :
    accepts x ((D).atGate i).out ↔
      ∃ j ∈ (C.gate i).inputs, C.val n d j x = (C.gate i).polarity := by
  obtain ⟨ha,he⟩ := realized C n d r u s hr h hc hb x hx
  have hm := (logs_mem C n d r u s _).mpr ⟨i,hi,rfl⟩
  exact ((gate_log C n d r u s hr h i).exactOn x (fun _ ht =>
    he _ (List.mem_flatMap.mpr ⟨_,hm,ht⟩))).trans (raw_spec h hc hi x ha)

theorem advance (hr : 0 < r) (h : C.Invariant n d r s) (hc : C.Ordered n) (hb : B) :
    C.Invariant n (d+1) r N ∧ (N).active.card = s.active.card.sqrt := by
  obtain ⟨hs,hh,hsmall⟩ := retain C n d r u s hr h hc hb
  refine ⟨?_,hh⟩
  have hl : (D).logs.length = C.gates.length := by simp [record]
  simp only [Record.next,hl]
  apply lift_layer hr (hs.trans h.sub) _ (at_gate C n d r u s hr h hc hb)
  intro i hi
  have hm := (logs_mem C n d r u s _).mpr ⟨i,hi,rfl⟩
  exact hsmall _ (List.mem_append_right _ (List.mem_map_of_mem hm))

end
end DAG

end FeasibleLowerBounds.Parity
