module
public import FeasibleLowerBounds.OliveiraWide

/-! Read the graph and clique predicates as finite mathematics. Every simple undirected graph has a representative, with one bit per ordered pair and zero diagonal. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Ordinary
open FeasibleLowerBounds.TermTime (Std std_lt)
open FeasibleLowerBounds.TermTime.Bridge (mask mask_le member)
open Finset
open scoped Classical
noncomputable section
variable {n s : ℕ}

def adj (n G : ℕ) : FeasibleLowerBounds.Graph := fun i j => i < n ∧ j < n ∧ Std.bit G (i*n+j)
def Simple (n : ℕ) (g : FeasibleLowerBounds.Graph) :=
  (∀ i, ¬g i i) ∧ (∀ i j, g i j ↔ g j i) ∧ ∀ i j, g i j → i < n ∧ j < n

theorem simple {G : ℕ} (h : Graph.simple Std n G) : Simple n (adj n G) := by
  refine ⟨fun i e => h.2.1 i ((std_lt ..).mpr e.1) e.2.2,?_,fun _ _ e => ⟨e.1,e.2.1⟩⟩
  intro i j
  constructor
  · exact fun e => ⟨e.2.1,e.1,(h.2.2 i ((std_lt ..).mpr e.1) j ((std_lt ..).mpr e.2.1)).mp e.2.2⟩
  exact fun e => ⟨e.2.1,e.1,(h.2.2 j ((std_lt ..).mpr e.1) i ((std_lt ..).mpr e.2.1)).mp e.2.2⟩

def table (h w : ℕ) (p : ℕ → ℕ → Prop) := mask (h*w) (fun a => p (a/w) (a%w))

theorem cell {h w i j : ℕ} (p : ℕ → ℕ → Prop) (hi : i < h) (hj : j < w) :
    Std.bit (table h w p) (i*w+j) ↔ p i j := by
  have hn : i*w+j < h*w := by
    have e := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at e
    omega
  rw [table,member _ hn,Nat.mul_comm i,Nat.mul_add_div (Nat.zero_lt_of_lt hj),
    Nat.mul_add_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.add_zero]

theorem encode {g : FeasibleLowerBounds.Graph} (h : Simple n g) :
    Graph.simple Std n (table n n g) ∧ adj n (table n n g) = g := by
  refine ⟨⟨mask_le ..,?_,?_⟩,?_⟩
  · intro i hi he
    exact h.1 i ((cell g ((std_lt ..).mp hi) ((std_lt ..).mp hi)).mp he)
  · intro i hi j hj
    have a := (std_lt ..).mp hi
    have b := (std_lt ..).mp hj
    exact (cell g a b).trans ((h.2.1 i j).trans (cell g b a).symm)
  funext i j
  apply propext
  exact ⟨fun e => (cell g e.1 e.2.1).mp e.2.2,fun e =>
    ⟨(h.2.2 i j e).1,(h.2.2 i j e).2,(cell g (h.2.2 i j e).1 (h.2.2 i j e).2).mpr e⟩⟩

def set (n x : ℕ) := (range n).filter (fun i => x.testBit i = true)
theorem inside (n x i : ℕ) : i ∈ set n x ↔ i < n ∧ Std.bit x i := by
  rw [set,mem_filter,mem_range]; rfl

theorem total (n x : ℕ) : Count.total Std x n = (set n x).card :=
  TermTime.Bridge.count n x

theorem as_set {x : ℕ} {S : VSet} (hs : S ⊆ range n)
    (h : ∀ i, i < n → (Std.bit x i ↔ i ∈ S)) : set n x = S := by
  ext i
  rw [inside]
  exact ⟨fun e => (h i e.1).mp e.2,fun e =>
    ⟨mem_range.mp (hs e),(h _ (mem_range.mp (hs e))).mpr e⟩⟩

theorem together (n G x : ℕ) :
    Simulation.clique Std n G x ↔ ∀ i ∈ set n x, ∀ j ∈ set n x, i ≠ j → adj n G i j := by
  simp only [inside]
  constructor
  · intro h i hi j hj hn
    exact ⟨hi.1,hj.1,h i ((std_lt ..).mpr hi.1) j ((std_lt ..).mpr hj.1) hi.2 hj.2 hn⟩
  intro h i hi j hj a b ne
  exact (h i ⟨(std_lt ..).mp hi,a⟩ j ⟨(std_lt ..).mp hj,b⟩ ne).2.2

theorem clique (n G k : ℕ) : Graph.has Std n G k ↔ FeasibleLowerBounds.Clique n k (adj n G) := by
  constructor
  · rintro ⟨x,_,hc,h⟩
    erw [total,TermTime.Bridge.literal] at hc
    exact ⟨set n x,filter_subset ..,hc,(together n G x).mp h⟩
  rintro ⟨S,hs,hc,h⟩
  let x := mask n (· ∈ S)
  have he : set n x = S := as_set hs fun _ hi => member _ hi
  refine ⟨x,mask_le ..,?_,(together n G x).mpr (by rw [he]; exact h)⟩
  erw [total n x,he,hc,TermTime.Bridge.literal]

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
