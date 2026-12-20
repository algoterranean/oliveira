module
public import FeasibleLowerBounds.Circuit
public import FeasibleLowerBounds.Select

/-! A deterministic table scan. The proof fields in Table disappear at runtime. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


variable {r P n s : ℕ}

def Table.append {c : Net n s} (d : Table r P c) (hr : 2 ≤ r) (hp : 2 ≤ P)
    (op : Op) (x y : Wire n s) : Table r P (c.push op x y) := by
  have hx := d.wire hr hp x
  have hy := d.wire hr hp y
  have ha : 0 < r*P := Nat.mul_pos (by omega) (by omega)
  let red := reduce hr hp (raw_bounded hx.bounded hy.bounded op)
  let new := lost r (x.terms d.v) (y.terms d.v) op
  refine ⟨Fin.cons red.family d.v,d.bad ∪ new,d.log ++ red.log,?_,?_,?_,?_⟩
  · rw [Nat.succ_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add d.losses
      (lost_size hx.bounded hx.links hy.links op))
  · have hs := raw_size (family_size hx.links hx.bounded ha)
      (family_size hy.links hy.bounded ha) hr ha op
    rw [List.length_append,Nat.succ_mul]
    exact Nat.add_le_add d.length ((Nat.le_add_right _ _).trans (red.length.trans hs))
  · intro f hf
    exact (List.mem_append.mp hf).elim (d.legal f) (red.legal f)
  · intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Net.values,Fin.cons_zero]
      exact combine op hx hy red
    | succ i =>
      simp only [Net.values,Fin.cons_succ]
      exact (d.approx i).weaken new red.log

def build (hr : 2 ≤ r) (hp : 2 ≤ P) : {s : ℕ} → (c : Net n s) → Table r P c
  | _, .empty => ⟨Fin.elim0,∅,[],by simp,by simp,by simp,fun i => i.elim0⟩
  | _, .push c op x y => (build hr hp c).append hr hp op x y

end FeasibleLowerBounds
