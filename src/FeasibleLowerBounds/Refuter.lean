module
public import FeasibleLowerBounds.Circuit
public import Mathlib.Data.Fintype.BigOperators

/-! §5 and §6.5. Transversal counting and extraction of a misclassified graph from the gate table. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


variable {k n r b s u : ℕ}

def Clique (n k : ℕ) (g : Graph) : Prop :=
  ∃ K : VSet, K ⊆ range n ∧ K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i ≠ j → g i j

theorem positive_yes {K : VSet} (h : K ⊆ range n) (hc : K.card = k) :
    Clique n k (positive K) := ⟨K,h,hc,fun _ hi _ hj hn => ⟨hn,hi,hj⟩⟩

theorem negative_no {a : Color} (h : ∀ v, a v < r) : ¬Clique n (r+1) (negative a) := by
  rintro ⟨K,_,hk,he⟩
  have hc := card_le_card_of_injOn (s := K) (t := range r) a
    (fun x _ => mem_range.mpr (h x))
    (fun i hi j hj e => by by_contra hne; exact he i hi j hj hne e)
  rw [card_range,hk] at hc
  omega

def slot (f : Fin k → Fin b) (i : Fin k) := i.val*b + (f i).val
def transversal (f : Fin k → Fin b) : VSet := univ.image (slot f)

theorem slot_lt {f g : Fin k → Fin b} {i j : Fin k} (h : i < j) :
    slot f i < slot g j := by
  have h₁ := Nat.mul_le_mul_right b (show i.val+1 ≤ j.val from h)
  rw [Nat.succ_mul] at h₁
  unfold slot
  have := (f i).isLt
  omega

theorem slot_unique {f g : Fin k → Fin b} {i j : Fin k} (h : slot f i = slot g j) : i = j := by
  rcases lt_trichotomy i j with hl|he|hg
  · exact ((slot_lt hl).ne h).elim
  · exact he
  · exact ((slot_lt hg).ne h.symm).elim

theorem transversal_card (f : Fin k → Fin b) : (transversal f).card = k := by
  rw [transversal,card_image_of_injOn (fun _ _ _ _ h => slot_unique h),card_univ,
    Fintype.card_fin]

theorem transversal_sub (f : Fin k → Fin b) (hn : k*b ≤ n) :
    transversal f ⊆ range n := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have h₁ := (Nat.mul_le_mul_right b (show i.val+1 ≤ k from i.isLt)).trans hn
  rw [Nat.succ_mul] at h₁
  exact mem_range.mpr ((Nat.add_lt_add_left (f i).isLt _).trans_le h₁)

theorem transversal_inj : Function.Injective (transversal (k := k) (b := b)) := by
  intro f g h
  funext i
  have hi : slot f i ∈ transversal g := h ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,he⟩ := mem_image.mp hi
  have := slot_unique he
  subst j
  exact Fin.ext (Nat.add_left_cancel he.symm)

theorem fresh_clique (bad : Family) (hle : bad.card < (n/k)^k) :
    ∃ K : VSet, K ⊆ range n ∧ K.card = k ∧ K ∉ bad := by
  let I : Finset (Fin k → Fin (n/k)) := univ
  have hs : (I.image transversal).card = (n/k)^k := by
    rw [card_image_of_injective I transversal_inj,card_univ,Fintype.card_pi_const,Fintype.card_fin]
  have hn : ¬I.image transversal ⊆ bad :=
    fun h => hle.not_ge (hs ▸ card_le_card h)
  obtain ⟨K,hK,hb⟩ := not_subset.mp hn
  obtain ⟨f,_,rfl⟩ := mem_image.mp hK
  exact ⟨_,transversal_sub f (Nat.mul_div_le _ _),transversal_card f,hb⟩

def Error (C : Circuit n s) (k : ℕ) (g : Graph) :=
  ¬(C.value g ↔ Clique n k g)

def Test (n r : ℕ) (g : Graph) :=
  (∃ K : VSet, K ⊆ range n ∧ K.card = r+1 ∧ g = positive K) ∨
  (∃ a : Color, (∀ i, a i < r) ∧ g = negative a)

theorem two_tests (C : Circuit n s) (hr : 2 ≤ r)
    (small : s * loss r (r*(r^r*u+r)) < (n/(r+1))^(r+1))
    (few : s * storage r (r*(r^r*u+r))^2 * r^r < 2^u) :
    ∃ g, Test n r g ∧ Error C (r+1) g := by
  obtain ⟨F,bad,log,h,hb,hl,ok⟩ := output C hr (show 2 ≤ r^r*u+r by omega)
  by_cases hempty : F = ∅
  · obtain ⟨K,hk,hc,hfresh⟩ := fresh_clique bad (hb.trans_lt small)
    refine ⟨positive K,.inl ⟨K,hk,hc,rfl⟩,fun he => ?_⟩
    obtain ⟨_,hs,_⟩ := h.pos K hc hfresh (he.mpr (positive_yes hk hc))
    simp [hempty] at hs
  · obtain ⟨S,hs⟩ := ne_empty_iff_nonempty.mp hempty
    obtain ⟨a,ha,hrb,hgood⟩ := paint log hr ok (h.bounded S hs).2.1
      ((Nat.mul_le_mul_right _ hl).trans_lt few)
    exact ⟨negative a,.inr ⟨a,ha,rfl⟩,fun he =>
      negative_no ha (he.mp (h.neg a hgood ⟨S,hs,hrb⟩))⟩

end FeasibleLowerBounds
