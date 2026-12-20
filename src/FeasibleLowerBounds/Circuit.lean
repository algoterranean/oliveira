module
public import FeasibleLowerBounds.Gate

/-! A topologically ordered DAG with uncharged input wires. Gate 0 is the newest gate. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


inductive Wire (n s : ℕ) where
  | zero
  | one
  | edge (i j : Fin n) (h : i ≠ j)
  | gate (i : Fin s)

inductive Net (n : ℕ) : ℕ → Type where
  | empty : Net n 0
  | push {s} (c : Net n s) (op : Op) (x y : Wire n s) : Net n (s+1)

structure Circuit (n s : ℕ) where
  net : Net n s
  out : Wire n s

variable {n s r P : ℕ}

def Wire.value (g : Graph) (v : Fin s → Prop) : Wire n s → Prop
  | .zero => False
  | .one => True
  | .edge i j _ => g i j
  | .gate i => v i

def Net.values (g : Graph) : {s : ℕ} → Net n s → Fin s → Prop
  | _,.empty => Fin.elim0
  | _,.push c op x y =>
    let v := c.values g
    Fin.cons (op.eval (x.value g v) (y.value g v)) v

def Circuit.value (c : Circuit n s) (g : Graph) := c.out.value g (c.net.values g)

def Wire.terms (v : Fin s → Family) : Wire n s → Family
  | .zero => ∅
  | .one => {∅}
  | .edge i j _ => {{i.val,j.val}}
  | .gate i => v i

structure Table (r P : ℕ) (c : Net n s) where
  v : Fin s → Family
  bad : Family
  log : List Flower
  losses : bad.card ≤ s * loss r (r*P)
  length : log.length ≤ s * storage r (r*P)^2
  legal : ∀ f ∈ log, Legal n r P f
  approx : ∀ i, Approx n r P bad log (fun g => c.values g i) (v i)

theorem tiny {F : Family} {A : ℕ} (ha : 0 < A) (h : F.card ≤ 1) : Links A F :=
  fun _ _ => (card_filter_le _ _).trans
    (h.trans (Nat.one_le_pow _ _ ha))

theorem Table.wire {c : Net n s} (d : Table r P c) (hr : 2 ≤ r) (hp : 2 ≤ P)
    (x : Wire n s) :
    Approx n r P d.bad d.log (fun g => x.value g (c.values g)) (x.terms d.v) := by
  have ha : 0 < r*P := Nat.mul_pos (by omega) (by omega)
  cases x with
  | gate i => exact d.approx i
  | zero =>
    refine ⟨by simp [Bounded,Wire.terms],tiny ha (by simp [Wire.terms]),?_,?_⟩
    · exact fun _ _ _ h => False.elim h
    · simp [Neg,Wire.terms]
  | one =>
    refine ⟨?_,tiny ha (by simp [Wire.terms]),?_,fun _ _ _ => trivial⟩
    · simp [Bounded,Fits,Wire.terms]
    · exact fun _ _ _ _ => ⟨∅,mem_singleton_self _,empty_subset _⟩
  | edge i j hij =>
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    refine ⟨?_,tiny ha (by simp [Wire.terms]),?_,?_⟩
    · simp only [Bounded,Wire.terms,mem_singleton,forall_eq,Fits,card_pair hne]
      exact ⟨insert_subset (mem_range.mpr i.isLt)
        (singleton_subset_iff.mpr (mem_range.mpr j.isLt)),hr,by decide⟩
    · rintro K _ _ ⟨_,hi,hj⟩
      exact ⟨_,mem_singleton_self _,insert_subset hi (singleton_subset_iff.mpr hj)⟩
    · intro a _ hn
      simp only [Neg,Wire.terms,mem_singleton,exists_eq_left,rainbow,coe_pair,
        Set.injOn_pair] at hn
      exact fun h => hne (hn h)

theorem table_exists (c : Net n s) (hr : 2 ≤ r) (hp : 2 ≤ P) :
    Nonempty (Table r P c) := by
  induction c with
  | empty =>
    exact ⟨⟨Fin.elim0,∅,[],by simp,by simp,by simp,fun i => i.elim0⟩⟩
  | @push s c op x y ih =>
    obtain ⟨d⟩ := ih
    have hx := d.wire hr hp x
    have hy := d.wire hr hp y
    have ha : 0 < r*P := Nat.mul_pos (by omega) (by omega)
    obtain ⟨red⟩ := reduce_exists (by omega : 0 < r) hp
      (raw_bounded hx.bounded hy.bounded op)
    let new := lost r (x.terms d.v) (y.terms d.v) op
    refine ⟨⟨Fin.cons red.family d.v,d.bad ∪ new,d.log ++ red.log,?_,?_,?_,?_⟩⟩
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

theorem output (C : Circuit n s) (hr : 2 ≤ r) (hp : 2 ≤ P) :
    ∃ F bad log, Approx n r P bad log C.value F ∧
      bad.card ≤ s * loss r (r*P) ∧ log.length ≤ s * storage r (r*P)^2 ∧
      ∀ f ∈ log, Legal n r P f := by
  obtain ⟨d⟩ := table_exists C.net hr hp
  exact ⟨_,_,_,d.wire hr hp C.out,d.losses,d.length,d.legal⟩

end FeasibleLowerBounds
