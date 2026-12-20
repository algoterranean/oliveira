module
public import FeasibleLowerBounds.ParityBounds

/-! §3.4. Two completions suffice even for MOD q. Select the number of extra ones using the initial residue. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace DAG

def iterate (C : DAG) (n r u : ℕ) : ℕ → State
  | 0 => start n
  | j+1 =>
    let s := iterate C n r u j
    (C.record n j r u s).next n r u s

variable {C : DAG} {n d r q u : ℕ} {s : State}

theorem layers (hc : C.Ordered n) (hr : 0 < r)
    (hb : ∀ j < d, Space n C.gates.length r u (roots n (j+1))) :
    let s := C.iterate n r u d
    C.Invariant n d r s ∧ s.active.card = roots n d := by
  induction d with
  | zero => exact ⟨initial C n hr,card_range n⟩
  | succ j ih =>
    obtain ⟨h,he⟩ := ih (fun i hi => hb _ (by omega))
    have sp := hb j (by omega)
    rw [roots,← he] at sp
    obtain ⟨h',he'⟩ := advance _ _ _ _ _ _ hr h hc sp
    exact ⟨h',he'.trans (congrArg Nat.sqrt he)⟩

def base (s : State) : Bits := fun i => if i ∈ s.active then false else s.preset i
def weight (n : ℕ) (x : Bits) := ((range n).filter fun i => x i = true).card
def modTest (q n : ℕ) (x : Bits) := decide (weight n x % q = 0)
def parity (n : ℕ) (x : Bits) := !(modTest 2 n x)

def delta (q k : ℕ) := if k%q = 0 then 1 else q-k%q

theorem delta_ok (hq : 2 ≤ q) (k : ℕ) :
    0 < delta q k ∧ delta q k < q ∧ ((k+delta q k)%q = 0 ↔ k%q ≠ 0) := by
  have := Nat.mod_lt k (show q > 0 by omega)
  unfold delta
  split
  · rename_i he
    rw [← Nat.mod_add_mod,he,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1 < q)]
    omega
  · rename_i he
    rw [← Nat.mod_add_mod,Nat.add_sub_of_le this.le,Nat.mod_self]
    omega

def first (T : VSet) (k : ℕ) := ((ordered T).take k).toFinset
def addOnes (s : State) (T : VSet) : Bits := fun i => if i ∈ T then true else base s i

theorem first_ok {T : VSet} {k : ℕ} (h : k ≤ T.card) :
    first T k ⊆ T ∧ (first T k).card = k := by
  refine ⟨fun i hi => (mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi)),?_⟩
  have hn : ((ordered T).take k).Nodup :=
    (sort_nodup _ _).sublist (List.take_sublist _ _)
  rw [first,List.toFinset_card_of_nodup hn,List.length_take,ordered,length_sort,min_eq_left h]

theorem weight_add (hu : s.active ⊆ range n) {T : VSet} (ht : T ⊆ s.active) :
    weight n (addOnes s T) = weight n (base s) + T.card := by
  let B := (range n).filter fun i => base s i = true
  have eq : ((range n).filter fun i => addOnes s T i = true) = B ∪ T := by
    ext i
    by_cases hi : i ∈ T
    · simp [addOnes,hi,hu (ht hi)]
    · simp [addOnes,hi,B]
  have hd : Disjoint B T := by
    apply disjoint_left.mpr
    intro i h h'
    have e := (mem_filter.mp h).2
    simp [base,ht h'] at e
  exact (congrArg card eq).trans (card_union_of_disjoint hd)

def alt (s : State) (n q i : ℕ) :=
  addOnes s (first (s.active \ s.support i) (delta q (weight n (base s))))

theorem pair (h : C.Invariant n d r s) (hi : C.output < C.limit n)
    (hq : 2 ≤ q) (hs : r + (q-1) ≤ s.active.card) :
    let y := alt s n q C.output
    C.val n d C.output (base s) = C.val n d C.output y ∧
      modTest q n (base s) ≠ modTest q n y := by
  let W := s.support C.output
  have hw := h.width C.output
  have hc := card_sdiff_add_card_eq_card (h.inside C.output)
  obtain ⟨_,hd,he⟩ := delta_ok hq (weight n (base s))
  obtain ⟨ht,ht'⟩ := first_ok (show delta q (weight n (base s)) ≤ (s.active \ W).card
    from by unfold W; omega)
  have hx : Extends s.active s.preset (base s) := fun i hi => by simp [base,hi]
  constructor
  · apply h.localizes C.output hi _ _ hx
    · intro i hi
      have hn := mt (fun hm => (mem_sdiff.mp (ht hm)).1) hi
      simp [alt,addOnes,hn,W,base,hi]
    · intro i hi
      have hn : i ∉ first (s.active \ W) (delta q (weight n (base s))) :=
        fun hm => (mem_sdiff.mp (ht hm)).2 hi
      unfold W at hn
      simp only [alt,addOnes,ite_eq_right hn]
  · dsimp only [alt,modTest]
    rw [weight_add h.sub (Subset.trans ht sdiff_subset),ht']
    simp [he]

end DAG

end FeasibleLowerBounds.Parity
