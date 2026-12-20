module
public import FeasibleLowerBounds.Resources

/-! Output representation, deterministic refuter and the fixed-power corollary. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Filter

variable {n s r : ℕ}

/-- An explicit n-by-n adjacency matrix. -/
def matrix (n : ℕ) (y : Answer) :=
  (List.range n).map fun i => (List.range n).map fun j => y.edge i j

theorem matrix_size (n : ℕ) (y : Answer) :
    (matrix n y).length = n ∧ ∀ row ∈ matrix n y, row.length = n := by
  simp [matrix]

theorem matrix_spec (y : Answer) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((matrix n y)[i]?.getD [])[j]?.getD false = true ↔ y.graph i j := by
  simp [matrix,List.getElem?_eq_getElem (show i < (List.range n).length by simpa),
    List.getElem?_eq_getElem (show j < (List.range n).length by simpa),Answer.edge_iff]

/-- Parameters in the form of the paper. The supplied word determines n. -/
def R (k : ℕ) (hk : 3 ≤ k) (z : List Bool) (C : Circuit z.length s) :=
  refute (k-1) (by omega) C

theorem deterministic (k : ℕ) (hk : 3 ≤ k) (z : List Bool) (C : Circuit z.length s)
    (hn : threshold (k-1) ≤ z.length)
    (hc : constant (k-1) * s * z.length.size^k < z.length^k) :
    Test z.length (k-1) (R k hk z C).graph ∧ Error C k (R k hk z C).graph := by
  have he : k-1+1 = k := by omega
  have h := refute_correct C (show 2 ≤ k-1 by omega) hn (by rw [he]; exact hc)
  rw [he] at h
  exact h

theorem refute_powers (ℓ : ℕ) :
    let q := max 2 ℓ
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ n^ℓ, ∀ C : Circuit n s,
      let g := (refute q (le_max_left _ _) C).graph
      Test n q g ∧ Error C (q+1) g := by
  let q := max 2 ℓ
  filter_upwards [eventually_ge_atTop (threshold q),log_saving (constant q) (q+1)]
    with n hn hs s h C
  have hp : 0 < n := Nat.zero_lt_of_lt hs
  refine refute_correct C (le_max_left _ _) hn ?_
  change constant q * s * n.size^(q+1) < n^(q+1)
  rw [Nat.mul_right_comm,pow_succ n,Nat.mul_comm (n^q)]
  exact Nat.mul_lt_mul_of_lt_of_le hs (h.trans (Nat.pow_le_pow_right hp (le_max_right _ _)))
    (by positivity)

theorem gate_cap (hr : 2 ≤ r) (hn : threshold r ≤ n)
    (small : constant r * s * n.size^(r+1) < n^(r+1)) : s ≤ n^(r+1) := by
  have h₀ := (max_le_iff.mp hn).1
  have h₁ : 0 < n.size := Nat.size_pos.mpr (by omega)
  have h₂ : 0 < constant r := by unfold constant scale; positivity
  exact ((Nat.le_mul_of_pos_left s h₂).trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos h₁))).trans small.le

theorem coloring_resources (C : Circuit n s) (hr : 2 ≤ r) (hn : threshold r ≤ n)
    (small : constant r * s * n.size^(r+1) < n^(r+1)) :
    let d := build hr (show 2 ≤ petals r n+r by omega) C.net
    let ds := compiled r n (firstRow (C.out.terms d.v)) d.log
    ds.length ≤ requests r n ∧ ds.flatten.flatten.length ≤ requests r n * petals r n * r ∧
      ∀ i a, (CliqueColoring.score r r i a ds).size ≤ bits r n := by
  let d := build hr (show 2 ≤ petals r n+r by omega) C.net
  have hf : (firstRow (C.out.terms d.v)).card ≤ r := by
    by_cases h : (C.out.terms d.v).Nonempty
    · exact ((d.wire hr (by omega) C.out).bounded _ (first_mem h)).2.1
    · have he : C.out.terms d.v = ∅ := not_nonempty_iff_eq_empty.mp h
      rw [he]
      simp [firstRow,rows]
  obtain ⟨hl,hok⟩ := compiled_spec d hr (gate_cap hr hn small) hf
  exact ⟨hl,literal_count hl hok,fun i a => score_width i a hl hok⟩

end FeasibleLowerBounds
