module
public import FeasibleLowerBounds.Paint

/-! One binary gate. Only discarded unions of size exactly r+1 enter the exception set. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


inductive Op where
  | join | meet

def Op.eval : Op → Prop → Prop → Prop
  | .join => Or
  | .meet => And

def unions (F G : Family) : Family := (F ×ˢ G).image fun p => p.1 ∪ p.2
def raw (r : ℕ) (F G : Family) : Op → Family
  | .join => F ∪ G
  | .meet => (unions F G).filter fun S => S.card ≤ r

def lost (r : ℕ) (F G : Family) : Op → Family
  | .join => ∅
  | .meet => (pairs F G (r+1)).image fun p => p.1 ∪ p.2

variable {n r A P : ℕ} {F G : Family}

theorem raw_bounded (hf : Bounded n r F) (hg : Bounded n r G) (op : Op) :
    Bounded n r (raw r F G op) := by
  intro S hs
  cases op with
  | join => exact (mem_union.mp hs).elim (hf S) (hg S)
  | meet =>
    obtain ⟨hm,hc⟩ := mem_filter.mp hs
    obtain ⟨⟨U,V⟩,huv,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨h₁,_,h₁'⟩ := hf U hu
    obtain ⟨h₂,_,h₂'⟩ := hg V hv
    refine ⟨union_subset h₁ h₂,hc,?_⟩
    have := card_union_le U V
    have := card_le_card (show U ⊆ U ∪ V from subset_union_left)
    have := card_le_card (show V ⊆ U ∪ V from subset_union_right)
    change (U ∪ V).card ≠ 1
    omega

theorem raw_size (hf : F.card ≤ storage r A) (hg : G.card ≤ storage r A)
    (hr : 2 ≤ r) (ha : 0 < A) (op : Op) :
    (raw r F G op).card ≤ storage r A ^ 2 := by
  rw [sq]
  cases op with
  | join =>
    have hl : 2 ≤ storage r A := by
      unfold storage
      exact (show 2 ≤ r+1 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add hf hg).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hl)
  | meet =>
    apply (card_filter_le _ _).trans
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul hf hg

theorem lost_size (hf : Bounded n r F) (hf' : Links A F) (hg' : Links A G) (op : Op) :
    (lost r F G op).card ≤ loss r A := by
  cases op with
  | join => exact Nat.zero_le _
  | meet => exact card_image_le.trans (pair_bound hf hf' hg')

theorem raw_pos {K : VSet} (op : Op) (hk : K.card = r+1) (hn : K ∉ lost r F G op)
    (h : op.eval (Pos K F) (Pos K G)) : Pos K (raw r F G op) := by
  cases op with
  | join =>
    rcases h with ⟨S,hs,hk⟩|⟨S,hs,hk⟩
    · exact ⟨S,mem_union_left _ hs,hk⟩
    · exact ⟨S,mem_union_right _ hs,hk⟩
  | meet =>
    obtain ⟨⟨S,hs,h₁⟩,⟨T,ht,h₂⟩⟩ := h
    have sub := union_subset h₁ h₂
    refine ⟨S ∪ T,mem_filter.mpr ⟨mem_image.mpr ⟨(S,T),mem_product.mpr ⟨hs,ht⟩,rfl⟩,?_⟩,sub⟩
    by_contra! hbig
    have he := eq_of_subset_of_card_le sub (by omega)
    exact hn (mem_image.mpr ⟨(S,T),mem_filter.mpr
      ⟨mem_product.mpr ⟨hs,ht⟩,he.symm ▸ hk⟩,he⟩)

theorem raw_neg {a : Color} (op : Op) (h : Neg a (raw r F G op)) :
    op.eval (Neg a F) (Neg a G) := by
  obtain ⟨S,hs,hc⟩ := h
  cases op with
  | join =>
    rcases mem_union.mp hs with hf|hg
    · exact Or.inl ⟨S,hf,hc⟩
    · exact Or.inr ⟨S,hg,hc⟩
  | meet =>
    obtain ⟨⟨U,V⟩,huv,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    exact ⟨⟨U,hu,fun _ hx _ hy => hc (mem_union_left _ hx) (mem_union_left _ hy)⟩,
      ⟨V,hv,fun _ hx _ hy => hc (mem_union_right _ hx) (mem_union_right _ hy)⟩⟩

theorem Op.mono (op : Op) {a b c d : Prop} (h : a → c) (h' : b → d) :
    op.eval a b → op.eval c d := by
  cases op with
  | join => exact Or.imp h h'
  | meet => exact And.imp h h'

def positive (K : VSet) : Graph := fun i j => i ≠ j ∧ i ∈ K ∧ j ∈ K
def negative (a : Color) : Graph := fun i j => a i ≠ a j

/-- An approximation with a *shared* set of exceptions and compression log. -/
structure Approx (n r P : ℕ) (bad : Family) (log : List Flower)
    (v : Graph → Prop) (F : Family) : Prop where
  bounded : Bounded n r F
  links : Links (r*P) F
  pos : ∀ K : VSet, K.card = r+1 → K ∉ bad → v (positive K) → Pos K F
  neg : ∀ a : Color, (∀ f ∈ log, Happy a f) → Neg a F → v (negative a)

variable {bad : Family} {log : List Flower} {v w : Graph → Prop}

theorem Approx.weaken (h : Approx n r P bad log v F) (B : Family) (L : List Flower) :
    Approx n r P (bad ∪ B) (log ++ L) v F where
  bounded := h.bounded
  links := h.links
  pos K hk hn := h.pos K hk fun hh => hn (mem_union_left _ hh)
  neg a ha := h.neg a fun _ hf => ha _ (List.mem_append_left _ hf)

theorem combine (op : Op) (hf : Approx n r P bad log v F) (hg : Approx n r P bad log w G)
    (d : Reduction n r P (raw r F G op)) :
    Approx n r P (bad ∪ lost r F G op) (log ++ d.log)
      (fun g => op.eval (v g) (w g)) d.family where
  bounded := d.bounded
  links := d.links
  pos K hk hn h := by
    have h₀ : K ∉ bad := fun hh => hn (mem_union_left _ hh)
    exact d.pos K (raw_pos op hk (fun hh => hn (mem_union_right _ hh))
      (op.mono (hf.pos K hk h₀) (hg.pos K hk h₀) h))
  neg a ha h := by
    have h₀ : ∀ f ∈ log, Happy a f := fun _ hh => ha _ (List.mem_append_left _ hh)
    exact op.mono (hf.neg a h₀) (hg.neg a h₀)
      (raw_neg op (d.neg a (fun _ hh => ha _ (List.mem_append_right _ hh)) h))

end FeasibleLowerBounds
