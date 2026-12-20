module
public import FeasibleLowerBounds.Bounds
public import FeasibleLowerBounds.Build

/-! Deterministic graph selection and its correctness for every well-typed circuit. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


variable {n k b r s u : ℕ}

def choices (b : ℕ) : (k : ℕ) → List (Fin k → Fin b)
  | 0 => [Fin.elim0]
  | k+1 => (List.finRange b).flatMap fun i => (choices b k).map (fun f => Fin.cons i f)

theorem choices_mem (f : Fin k → Fin b) : f ∈ choices b k := by
  induction k with
  | zero =>
    exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ k ih =>
    exact List.mem_flatMap.mpr ⟨f 0,List.mem_finRange _,List.mem_map.mpr
      ⟨Fin.tail f,ih _,Fin.cons_self_tail f⟩⟩

theorem choices_size (b k : ℕ) : (choices b k).length = b^k := by
  induction k with
  | zero => simp [choices]
  | succ k ih =>
    rw [choices,List.length_flatMap]
    simp [ih,pow_succ,Nat.mul_comm]

def missing (n k : ℕ) (bad : Family) : VSet :=
  (((choices (n/k) k).map transversal).find? (fun K => decide (K ∉ bad))).getD ∅

theorem missing_ok (bad : Family) (small : bad.card < (n/k)^k) :
    let K := missing n k bad
    K ⊆ range n ∧ K.card = k ∧ K ∉ bad := by
  let xs := (choices (n/k) k).map transversal
  let p (K : VSet) := decide (K ∉ bad)
  have existsGood : (xs.find? p).isSome := by
    apply List.find?_isSome.mpr
    by_contra! h
    have hs : univ.image (transversal (k := k) (b := n/k)) ⊆ bad := by
      intro K hK
      obtain ⟨f,_,rfl⟩ := mem_image.mp hK
      have hn := h (transversal f) (List.mem_map.mpr ⟨_,choices_mem f,rfl⟩)
      simpa [p] using hn
    have hh := card_le_card hs
    rw [card_image_of_injective _ transversal_inj,card_univ,Fintype.card_pi_const,
      Fintype.card_fin] at hh
    exact small.not_ge hh
  obtain ⟨K,hK⟩ := Option.isSome_iff_exists.mp existsGood
  have he : missing n k bad = K := by
    change (xs.find? p).getD ∅ = K
    rw [hK]
    rfl
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hK)
  simp only [he]
  exact ⟨transversal_sub f (Nat.mul_div_le _ _),transversal_card f,
    of_decide_eq_true (show p (transversal f) = true from List.find?_some hK)⟩

inductive Answer where
  | clique (K : VSet)
  | partition (a : Color)

def Answer.graph : Answer → Graph
  | .clique K => positive K
  | .partition a => negative a

def Answer.edge : Answer → ℕ → ℕ → Bool
  | .clique K,i,j => decide (i ≠ j ∧ i ∈ K ∧ j ∈ K)
  | .partition a,i,j => decide (a i ≠ a j)

theorem Answer.edge_iff (y : Answer) (i j : ℕ) : y.edge i j = true ↔ y.graph i j := by
  cases y <;> simp [edge,graph,positive,negative]

def select (C : Circuit n s) (r u : ℕ) (hr : 2 ≤ r) : Answer :=
  let d := build hr (show 2 ≤ r^r*u+r by omega) C.net
  let F := C.out.terms d.v
  if F = ∅ then .clique (missing n (r+1) d.bad)
  else .partition (assign n r u (firstRow F) d.log)

theorem select_ok (C : Circuit n s) (hr : 2 ≤ r)
    (small : s * loss r (r*(r^r*u+r)) < (n/(r+1))^(r+1))
    (few : s * storage r (r*(r^r*u+r))^2 * r^r < 2^u) :
    let g := (select C r u hr).graph
    Test n r g ∧ Error C (r+1) g := by
  have hp : 2 ≤ r^r*u+r := by omega
  let d := build hr hp C.net
  let F := C.out.terms d.v
  have h : Approx n r (r^r*u+r) d.bad d.log C.value F := d.wire hr hp C.out
  unfold select
  by_cases hF : F = ∅
  · rw [ite_eq_left_iff.mpr (fun hn => (hn hF).elim)]
    obtain ⟨hk,hc,hfresh⟩ := missing_ok d.bad (d.losses.trans_lt small)
    refine ⟨.inl ⟨_,hk,hc,rfl⟩,fun he => ?_⟩
    obtain ⟨_,hs,_⟩ := h.pos _ hc hfresh (he.mpr (positive_yes hk hc))
    simp [hF] at hs
  · rw [ite_eq_right hF]
    have hs := first_mem (ne_empty_iff_nonempty.mp hF)
    obtain ⟨ha,hrb,hgood⟩ := assign_ok d.log hr d.legal (h.bounded _ hs).2.1
      ((Nat.mul_le_mul_right _ d.length).trans_lt few)
    exact ⟨.inr ⟨_,ha,rfl⟩,fun he =>
      negative_no ha (he.mp (h.neg _ hgood ⟨_,hs,hrb⟩))⟩

def refute (r : ℕ) (hr : 2 ≤ r) (C : Circuit n s) := select C r (rounds r n) hr

theorem refute_correct (C : Circuit n s) (hr : 2 ≤ r) (hn : threshold r ≤ n)
    (small : constant r * s * n.size^(r+1) < n^(r+1)) :
    Test n r (refute r hr C).graph ∧ Error C (r+1) (refute r hr C).graph :=
  select_ok (u := rounds r n) C hr (loss_small hn small)
    (storage_small hr hn (loss_small hn small))

end FeasibleLowerBounds
