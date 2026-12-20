module
public import FeasibleLowerBounds.ParityFinish

/-! Theorem 1.1 and Corollary 4.1, standard-model correctness. The length marker is a list so leading zeroes are preserved. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace DAG
open Filter

def read (l : List Bool) : Bits := fun i => l[i]?.getD false
def write (n : ℕ) (x : Bits) := (List.range n).map x

/-- Full-depth interpretation. On an ordered DAG the gate count suffices. -/
def eval (C : DAG) (n : ℕ) (x : Bits) := C.val n C.gates.length C.output x

def target (q n : ℕ) (flip : Bool) (x : Bits) :=
  if flip then !modTest q n x else modTest q n x

def candidate (C : DAG) (n d ℓ q : ℕ) (flip : Bool) :=
  let s := C.iterate n (rank d ℓ) (rounds ℓ n) d
  let x := base s
  if C.val n d C.output x = target q n flip x then alt s n q C.output else x

def refute (C : DAG) (z : List Bool) (d ℓ q : ℕ) (flip : Bool) : List Bool :=
  let n := z.length
  if C.Valid n d ∧ C.gates.length ≤ n^ℓ then write n (C.candidate n d ℓ q flip)
  else List.replicate n false

variable {C : DAG} {n d ℓ q : ℕ}

theorem output_length (C : DAG) (z : List Bool) (d ℓ q : ℕ) (flip : Bool) :
    (C.refute z d ℓ q flip).length = z.length := by
  dsimp only [refute]
  split <;> simp [write]

theorem enough_depth (h : C.Ordered n) (k i : ℕ) (hi : i < C.limit n) (hk : i < n+2+k) :
    C.ready n k i = true := by
  induction k generalizing i with
  | zero => simpa [ready] using hk
  | succ k ih =>
    simp only [ready,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true]
    by_cases hx : i < n+2
    · exact .inl hx
    right
    intro j hj
    have hi' : i-(n+2) ∈ range C.gates.length := mem_range.mpr (by unfold limit at hi; omega)
    have ht : j ∈ (C.gate (i-(n+2))).inputs := (mem_sort _).mp hj
    have hlt := mem_range.mp (h.2 _ hi' ht)
    exact ih j (by omega) (by omega)

theorem eval_eq (h : C.Valid n d) (x : Bits) : C.eval n x = C.val n d C.output x := by
  have he := C.stable n C.gates.length _ x (enough_depth h.1 _ _ h.1.1 h.1.1) d
  rw [Nat.add_comm] at he
  exact he.symm.trans (C.stable n d _ x (h.2 _ (mem_range.mpr h.1.1)) _)

theorem val_congr (C : DAG) (n d i : ℕ) {x y : Bits} (h : Agree (range n) x y) :
    C.val n d i x = C.val n d i y := by
  have hs (j : ℕ) : source n j x = source n j y := by
    unfold source
    split
    · exact h _ (mem_range.mpr (by assumption))
    · rfl
  induction d generalizing i with
  | zero => exact hs i
  | succ d ih =>
    rw [val,val,hs,funext ih]

theorem roundtrip (n : ℕ) (x : Bits) : Agree (range n) (read (write n x)) x := by
  intro i hi
  simp [read,write,List.getElem?_range (mem_range.mp hi)]

theorem target_congr (n q : ℕ) (flip : Bool) {x y : Bits} (h : Agree (range n) x y) :
    target q n flip x = target q n flip y := by
  have he : weight n x = weight n y := congrArg card
    (filter_congr (fun i hi => by rw [h i hi]))
  simp [target,modTest,he]

theorem candidate_correct (h : C.Valid n d) (hq : 2 ≤ q) (flip : Bool)
    (hs : rank d ℓ + (q-1) ≤ roots n d)
    (hb : ∀ j < d, Space n C.gates.length (rank d ℓ) (rounds ℓ n) (roots n (j+1))) :
    let x := C.candidate n d ℓ q flip
    C.eval n x ≠ target q n flip x := by
  obtain ⟨hinv,he⟩ := layers h.1 (cut_spec d ℓ).1 hb
  obtain ⟨same,diff⟩ := pair hinv h.1.1 hq (he.symm ▸ hs)
  dsimp only [candidate]
  rw [eval_eq h]
  split
  · rename_i hh
    rw [← same,hh]
    cases flip <;> simpa [target] using diff
  · assumption

theorem eventually_correct (d ℓ q : ℕ) (hq : 2 ≤ q) (flip : Bool) :
    ∃ N : ℕ, ∀ z : List Bool, N ≤ z.length → ∀ C : DAG,
      C.Valid z.length d → C.gates.length ≤ z.length^ℓ →
      let y := C.refute z d ℓ q flip
      y.length = z.length ∧ C.eval z.length (read y) ≠ target q z.length flip (read y) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_space d ℓ (q-1))
  refine ⟨N,fun z hz C hc hs => ⟨output_length ..,?_⟩⟩
  obtain ⟨hh,hb⟩ := hN z.length hz
  have h := candidate_correct hc hq flip hh (hb C.gates.length hs)
  let x := C.candidate z.length d ℓ q flip
  have e := roundtrip z.length x
  have he : C.refute z d ℓ q flip = write z.length x := by
    simp only [refute,ite_eq_left (And.intro hc hs)]; rfl
  rw [he,eval,val_congr C _ _ _ e,target_congr _ _ _ e]
  exact h

def parityRefuter (d ℓ : ℕ) (z : List Bool) (C : DAG) := C.refute z d ℓ 2 true
def modRefuter (d ℓ q : ℕ) (z : List Bool) (C : DAG) := C.refute z d ℓ q false

theorem parity_correct (d ℓ : ℕ) :
    ∃ N : ℕ, ∀ z : List Bool, N ≤ z.length → ∀ C : DAG,
      C.Valid z.length d → C.gates.length ≤ z.length^ℓ →
      let y := parityRefuter d ℓ z C
      y.length = z.length ∧ C.eval z.length (read y) ≠ parity z.length (read y) :=
  eventually_correct d ℓ 2 (by decide) true

theorem mod_correct (d ℓ q : ℕ) (hq : 2 ≤ q) :
    ∃ N : ℕ, ∀ z : List Bool, N ≤ z.length → ∀ C : DAG,
      C.Valid z.length d → C.gates.length ≤ z.length^ℓ →
      let y := modRefuter d ℓ q z C
      y.length = z.length ∧ C.eval z.length (read y) ≠ modTest q z.length (read y) :=
  eventually_correct d ℓ q hq false

end DAG

end FeasibleLowerBounds.Parity
