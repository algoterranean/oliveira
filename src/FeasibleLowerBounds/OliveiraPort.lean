module
public import FeasibleLowerBounds.OliveiraGraph

/-! Ordinary wire encodings for both gate conventions. The fallback sources are constants or genuine undirected edge variables. -/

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

abbrev Pin (n s : ℕ) := FeasibleLowerBounds.Wire n s
def points : Pin n s → VSet
  | .edge i j _ => {i.val,j.val}
  | _ => ∅

def active : Pin n s → Prop
  | .edge .. | .one => True
  | _ => False

def source (n h : ℕ) (p : ℕ → Pin n s) : Source.ListIn Std :=
  ⟨mask h (fun u => active (p u)),table h n (fun u v => v ∈ points (p u))⟩

theorem in_range (x : Pin n s) : points x ⊆ range n := by
  cases x with
  | edge i j _ => simp [points,insert_subset_iff]
  | _ => simp [points]

theorem row_bits {h w i j : ℕ} (p : ℕ → ℕ → Prop) (hi : i < h) (hj : j < w) :
    Std.bit (Link.row Std (table h w p) w i) j ↔ p i j :=
  (Link.entry ..).trans ((and_iff_right ((std_lt ..).mpr hj)).trans (cell p hi hj))

theorem vertex_set {h u : ℕ} (p : ℕ → Pin n s) (hu : u < h) :
    set n (Source.vertices Std n (source n h p) u) = points (p u) :=
  as_set (in_range _) (fun _ hv => row_bits (fun a b => b ∈ points (p a)) hu hv)

theorem source_valid {h u : ℕ} (p : ℕ → Pin n s) (hu : u < h) :
    Source.valid Std n (source n h p) u := by
  intro _
  unfold Source.legal
  erw [total,vertex_set p hu]
  change (points (p u)).card = 0 ∨ (points (p u)).card = 2
  cases p u with
  | edge i j ne => simp [points,show i.val ≠ j.val from fun h => ne (Fin.ext h)]
  | _ => simp [points]

theorem edge_test {i j : Fin n} (hne : i ≠ j) {g : FeasibleLowerBounds.Graph} (hg : Simple n g) :
    (∀ a ∈ ({i.val,j.val} : VSet), ∀ b ∈ ({i.val,j.val} : VSet), a ≠ b → g a b) ↔
      g i.val j.val := by
  constructor
  · intro h
    exact h _ (by simp) _ (by simp) (fun e => hne (Fin.ext e))
  intro h a ha b hb hne'
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (hne' rfl).elim
  · exact h
  · exact (hg.2.1 ..).mp h
  exact (hne' rfl).elim

def localBit (G : ℕ) (x : Pin n s) :=
  active x ∧ ∀ i ∈ points x, ∀ j ∈ points x, i ≠ j → adj n G i j

theorem external {h u : ℕ} (p : ℕ → Pin n s) (hu : u < h) (G : ℕ) :
    (Std.bit (source n h p).mask u ∧
      Simulation.clique Std n G (Source.vertices Std n (source n h p) u)) ↔ localBit G (p u) := by
  erw [together,vertex_set p hu]
  exact and_congr (member _ hu) Iff.rfl

def refers (x : Pin n s) (k : ℕ) := ∃ i : Fin s, x = .gate i ∧ k = i.val
def earlier (r : ℕ) (x : Pin n s) := ∀ k, refers x k → k < r
def links (h w : ℕ) (p : ℕ → Pin n s) := table h w (fun u k => refers (p u) k)
def prior (h w : ℕ) (p : ℕ → Pin n s) (u r : ℕ) : ℕ :=
  Count.first Std (Link.row Std (links h w p) w u) r

theorem lookup {h w u r : ℕ} (p : ℕ → Pin n s) (hu : u < h) (hr : r ≤ w)
    (he : earlier r (p u)) :
    (prior h w p u r < r ↔ ∃ i, p u = .gate i) ∧
    ∀ i, p u = .gate i → prior h w p u r = i.val := by
  let X := Link.row Std (links h w p) w u
  have heq (k : ℕ) (hk : k < r) : Std.bit X k ↔ refers (p u) k :=
    row_bits (fun a b => refers (p a) b) hu (Nat.lt_of_lt_of_le hk hr)
  have hit (i : Fin s) (e : p u = .gate i) : prior h w p u r < r := by
    have hi := he i.val ⟨i,e,rfl⟩
    exact (std_lt ..).mp ((Count.positive_iff Std X r).mp (Count.positive_of_hit Std
      ((std_lt ..).mpr hi) ((heq _ hi).mpr ⟨i,e,rfl⟩)))
  have get (hp : prior h w p u r < r) : refers (p u) (prior h w p u r) :=
    (heq _ hp).mp (Count.first_hit Std (X := X) (n := r) ((std_lt ..).mpr hp))
  refine ⟨⟨fun h => (get h).imp fun _ e => e.1,fun ⟨i,e⟩ => hit i e⟩,?_⟩
  intro i e
  obtain ⟨j,hj,hk⟩ := get (hit i e)
  rw [e] at hj
  cases hj
  exact hk

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
