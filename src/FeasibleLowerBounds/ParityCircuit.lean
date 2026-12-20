module
public import FeasibleLowerBounds.ParityDNF

/-! Depth-bounded shared circuits. Wires below n are variables, n and n+1 are constants, the rest name gates. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

open Signed

inductive Gate
  | any (pred : VSet)
  | all (pred : VSet)
  | neg (pred : ℕ)
  deriving DecidableEq

def Gate.inputs : Gate → VSet
  | .any S | .all S => S
  | .neg i => {i}

def Gate.polarity : Gate → Bool
  | .any _ => true
  | _ => false

def Gate.finish : Gate → Bool → Bool
  | .all _ => Bool.not
  | _ => id

def Gate.eval (g : Gate) (v : Bits) := g.finish (decide (∃ i ∈ g.inputs, v i = g.polarity))

@[simp] theorem any_spec (S : VSet) (v : Bits) :
    (Gate.any S).eval v = true ↔ ∃ i ∈ S, v i = true := by
  exact ⟨of_decide_eq_true,decide_eq_true⟩

@[simp] theorem all_spec (S : VSet) (v : Bits) :
    (Gate.all S).eval v = true ↔ ∀ i ∈ S, v i = true := by
  rw [Gate.eval, Gate.finish, Bool.not_eq_true', decide_eq_false_iff_not]
  simp [Gate.inputs,Gate.polarity]

@[simp] theorem neg_spec (i : ℕ) (v : Bits) :
    (Gate.neg i).eval v = !v i := by
  simp [Gate.eval,Gate.finish,Gate.inputs,Gate.polarity]

structure DAG where
  gates : List Gate
  output : ℕ

namespace DAG
variable (C : DAG)

def limit (n : ℕ) := n+2+C.gates.length
def gate (j : ℕ) := C.gates[j]?.getD (.any ∅)
def source (n i : ℕ) (x : Bits) := if i < n then x i else decide (i = n+1)

def val (n : ℕ) : ℕ → ℕ → Bits → Bool
  | 0, i, x => source n i x
  | d+1, i, x => if i < n+2 then source n i x else
      (C.gate (i-(n+2))).eval (fun j => val n d j x)

def ready (n : ℕ) : ℕ → ℕ → Bool
  | 0, i => decide (i < n+2)
  | d+1, i => decide (i < n+2) ||
      (ordered (C.gate (i-(n+2))).inputs).all (ready n d)

def Ordered (n : ℕ) :=
  C.output < C.limit n ∧ ∀ j ∈ range C.gates.length, (C.gate j).inputs ⊆ range (n+2+j)

instance (n : ℕ) : Decidable (C.Ordered n) := by unfold Ordered; infer_instance

def Valid (n d : ℕ) :=
  C.Ordered n ∧ ∀ i ∈ range (C.limit n), C.ready n d i = true

instance (n d : ℕ) : Decidable (C.Valid n d) := by unfold Valid; infer_instance

theorem stable (n d i : ℕ) (x : Bits) (h : C.ready n d i = true) (j : ℕ) :
    C.val n (d+j) i x = C.val n d i x := by
  induction d generalizing i with
  | zero =>
    have hh := of_decide_eq_true h
    cases j <;> simp [val,hh]
  | succ d ih =>
    rw [Nat.succ_add,val,val]
    split
    · rfl
    rename_i ht
    simp [ready,ht,ordered] at h
    unfold Gate.eval
    congr 2
    apply propext
    refine exists_congr fun u => and_congr_right fun hu => ?_
    dsimp only
    rw [ih u (h u hu)]

def raw (a : Bits) (W : ℕ → VSet) (n d j : ℕ) :=
  let g := C.gate j
  g.inputs.biUnion fun i => table a (W i) (C.val n d i) g.polarity

structure State where
  active : VSet
  preset : Bits
  support : ℕ → VSet

structure Invariant (n d r : ℕ) (s : State) : Prop where
  sub : s.active ⊆ range n
  inside : ∀ i, s.support i ⊆ s.active
  width : ∀ i, (s.support i).card ≤ r
  localizes : ∀ i < C.limit n, Local s.active s.preset (s.support i) (C.val n d i)

variable {C} {n d r j : ℕ} {s : State}

theorem inputs_lt (hc : C.Ordered n) (hj : j ∈ range C.gates.length)
    {i : ℕ} (hi : i ∈ (C.gate j).inputs) : i < C.limit n := by
  have h := mem_range.mp (hc.2 j hj hi)
  have h' := mem_range.mp hj
  unfold limit
  omega

theorem raw_spec (h : C.Invariant n d r s) (hc : C.Ordered n)
    (hj : j ∈ range C.gates.length) (x : Bits) (hx : Extends s.active s.preset x) :
    accepts x (C.raw s.preset s.support n d j) ↔
      ∃ i ∈ (C.gate j).inputs, C.val n d i x = (C.gate j).polarity := by
  constructor
  · rintro ⟨T,ht,hT⟩
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp ht
    exact ⟨i,hi,(table_iff (h.inside i) (h.localizes i (inputs_lt hc hj hi)) hx).mp ⟨T,hm,hT⟩⟩
  · rintro ⟨i,hi,he⟩
    obtain ⟨T,ht,hT⟩ := (table_iff (h.inside i) (h.localizes i (inputs_lt hc hj hi)) hx).mpr he
    exact ⟨T,mem_biUnion.mpr ⟨i,hi,ht⟩,hT⟩

theorem raw_narrow (h : C.Invariant n d r s) (j : ℕ) :
    Narrow s.active r (C.raw s.preset s.support n d j) := by
  intro T ht
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp ht
  obtain ⟨v,_,rfl⟩ := mem_image.mp hm
  exact line_fit (h.width i) (h.inside i) v

theorem raw_card (h : C.Invariant n d r s) (hc : C.Ordered n)
    (hj : j ∈ range C.gates.length) :
    (C.raw s.preset s.support n d j).card ≤ C.limit n * 2^r := by
  apply (card_biUnion_le_card_mul _ _ (2^r) ?_).trans
  · apply Nat.mul_le_mul_right
    rw [← card_range (C.limit n)]
    exact card_le_card fun _ hi => mem_range.mpr (inputs_lt hc hj hi)
  · intro i _
    apply card_image_le.trans
    apply (card_filter_le _ _).trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (h.width i)

def single (U : VSet) (i : ℕ) := ({i} : VSet) ∩ U

theorem single_le (U : VSet) (i : ℕ) : (single U i).card ≤ 1 :=
  (card_le_card inter_subset_left).trans (card_singleton _).le

theorem single_local (U : VSet) (a : Bits) (n i : ℕ) : Local U a (single U i) (source n i) := by
  intro x y hx hy h
  have he : x i = y i := by
    by_cases hi : i ∈ U
    · exact h i (mem_inter.mpr ⟨mem_singleton_self _,hi⟩)
    exact (hx i hi).trans (hy i hi).symm
  simp [source,he]

def start (n : ℕ) : State := ⟨range n,fun _ => false,single (range n)⟩

theorem initial (C : DAG) (n : ℕ) (hr : 0 < r) : C.Invariant n 0 r (start n) :=
  ⟨subset_refl _,fun _ => inter_subset_right,fun i => (single_le _ i).trans hr,
    fun i _ => single_local _ _ n i⟩

end DAG

end FeasibleLowerBounds.Parity
