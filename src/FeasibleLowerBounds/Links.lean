module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! §3.2 and §5.1. Uniform links, storage and exact-size AND losses. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


abbrev VSet := Finset ℕ
abbrev Family := Finset VSet
abbrev Graph := ℕ → ℕ → Prop
abbrev Color := ℕ → ℕ

def Fits (n r : ℕ) (S : VSet) := S ⊆ range n ∧ S.card ≤ r ∧ S.card ≠ 1
def Bounded (n r : ℕ) (F : Family) := ∀ S ∈ F, Fits n r S

def link (F : Family) (t : ℕ) (U : VSet) :=
  F.filter fun S => S.card = t ∧ U ⊆ S

@[simp] theorem mem_link {F : Family} {t : ℕ} {S U : VSet} :
    S ∈ link F t U ↔ S ∈ F ∧ S.card = t ∧ U ⊆ S := mem_filter

def Links (A : ℕ) (F : Family) : Prop := ∀ t U, (link F t U).card ≤ A^(t-U.card)

def storage (r A : ℕ) := (r+1)*A^r
def loss (r A : ℕ) := (r+1)^2 * 2^r * A^(r+1)

variable {n r A : ℕ} {F G : Family}

theorem layer_size (h : Links A F) (t : ℕ) : (link F t ∅).card ≤ A^t := by
  simpa using h t ∅

theorem cover {α β : Type} [DecidableEq β] {s : Finset β} (I : Finset α)
    (B : α → Finset β) (b : ℕ) (size : ∀ i ∈ I, (B i).card ≤ b)
    (cov : ∀ x ∈ s, ∃ i ∈ I, x ∈ B i) : s.card ≤ I.card * b :=
  (card_le_card (show s ⊆ I.biUnion B from fun x hx => mem_biUnion.mpr (cov x hx))).trans
    (card_biUnion_le_card_mul I B b size)

theorem family_size (h : Links A F) (hf : Bounded n r F) (ha : 0 < A) :
    F.card ≤ storage r A := by
  unfold storage
  have hc := cover (s := F) (range (r+1)) (fun t => link F t ∅) (A^r)
    (fun t ht => (layer_size h t).trans (Nat.pow_le_pow_right ha
      (Nat.le_of_lt_succ (mem_range.mp ht))))
    (fun S hs => ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le (hf S hs).2.1),
      mem_link.mpr ⟨hs,rfl,empty_subset _⟩⟩)
  simpa only [card_range] using hc

def partners (G : Family) (k : ℕ) (S : VSet) :=
  G.filter fun T => (S ∪ T).card = k

/-- Once S and its intersection U with T are fixed, the size of T is
forced. Thus no second sum over term sizes is needed. -/
theorem partner_bound {S : VSet} (h : Links A G) (hs : S.card ≤ r) :
    (partners G (r+1) S).card ≤ 2^r * A^(r+1-S.card) := by
  let d := r+1-S.card
  apply (cover S.powerset (fun U => link G (d+U.card) U) (A^d) ?_ ?_).trans
  · rw [card_powerset]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)
  · intro U _
    simpa using h (d+U.card) U
  · intro T ht
    obtain ⟨hg,hk⟩ := mem_filter.mp ht
    have := card_union_add_card_inter S T
    refine ⟨S ∩ T,mem_powerset.mpr inter_subset_left,mem_link.mpr
      ⟨hg,?_,inter_subset_right⟩⟩
    dsimp [d]
    omega

def pairs (F G : Family) (k : ℕ) := (F ×ˢ G).filter fun p => (p.1 ∪ p.2).card = k

def layerPairs (F G : Family) (k t : ℕ) :=
  (link F t ∅).biUnion fun S => (partners G k S).image fun T => (S,T)

theorem layerPairs_bound (hf : Links A F) (hg : Links A G) {t : ℕ} (ht : t ≤ r) :
    (layerPairs F G (r+1) t).card ≤ 2^r * A^(r+1) := by
  unfold layerPairs
  apply (card_biUnion_le_card_mul _ _ (2^r * A^(r+1-t)) ?_).trans
  · apply (Nat.mul_le_mul_right _ (layer_size hf t)).trans
    rw [← Nat.mul_assoc,Nat.mul_comm (A^t), Nat.mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  · intro S hs
    have he := (mem_link.mp hs).2.1
    exact card_image_le.trans (by rw [← he]; exact partner_bound hg (he.le.trans ht))

theorem pair_bound_sharp (h : Bounded n r F) (hf : Links A F) (hg : Links A G) :
    (pairs F G (r+1)).card ≤ (r+1) * (2^r * A^(r+1)) := by
  apply (cover (range (r+1)) (layerPairs F G (r+1)) (2^r * A^(r+1)) ?_ ?_).trans
  · rw [card_range]
  · exact fun t ht => layerPairs_bound hf hg (Nat.le_of_lt_succ (mem_range.mp ht))
  · rintro ⟨S,T⟩ hp
    obtain ⟨hst,hk⟩ := mem_filter.mp hp
    obtain ⟨hs,ht⟩ := mem_product.mp hst
    exact ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le (h S hs).2.1),
      mem_biUnion.mpr ⟨S,mem_link.mpr ⟨hs,rfl,empty_subset _⟩,
        mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,hk⟩,rfl⟩⟩⟩

theorem pair_bound (h : Bounded n r F) (hf : Links A F) (hg : Links A G) :
    (pairs F G (r+1)).card ≤ loss r A := by
  apply (pair_bound_sharp h hf hg).trans
  rw [loss,Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)

end FeasibleLowerBounds
