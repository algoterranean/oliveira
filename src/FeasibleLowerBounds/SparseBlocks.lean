module
public import FeasibleLowerBounds.SparseScore

/-! Lemma 3.4. Blocks of positions in a sorted active set. No position in the tail is eligible. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

open CliqueColoring
namespace Blocks

def atPos (U : VSet) (i : ℕ) := (ordered U)[i]?.getD 0
def slots (U : VSet) (b : ℕ) (S : VSet) :=
  (range (b*b)).filter fun i => atPos U i ∈ S

def separated (b : ℕ) (T : VSet) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i/b = j/b → i = j

instance (b : ℕ) (T : VSet) : Decidable (separated b T) := by
  unfold separated
  infer_instance

def event (b : ℕ) (T : VSet) : Word :=
  (ordered T).map fun i => (i/b,i%b)

def listFor (U : VSet) (b t : ℕ) (S : VSet) :=
  (rows (((slots U b S).powersetCard t).filter (separated b))).map (event b)

def indices (b : ℕ) (a : Coloring) := (range b).image fun j => b*j+a j

def free (U : VSet) (b t : ℕ) (ss : List VSet) :=
  (indices b (paint b (ss.flatMap (listFor U b t)) b)).image (atPos U)

variable {U S : VSet} {b t : ℕ} {ss : List VSet}

theorem pos_mem (h : b*b ≤ U.card) {i : ℕ} (hi : i ∈ range (b*b)) : atPos U i ∈ U := by
  have hh := (mem_range.mp hi).trans_le h
  have hs : i < (ordered U).length := by simpa [ordered] using hh
  rw [atPos,List.getElem?_eq_getElem hs,Option.getD_some]
  exact (mem_sort (· ≤ ·)).mp (List.getElem_mem hs)

theorem pos_inj (h : b*b ≤ U.card) : Set.InjOn (atPos U) (range (b*b)) := by
  intro i hi j hj he
  have hs : i < (ordered U).length := by simpa [ordered] using (mem_range.mp hi).trans_le h
  have ht : j < (ordered U).length := by simpa [ordered] using (mem_range.mp hj).trans_le h
  rw [atPos,atPos,List.getElem?_eq_getElem hs,List.getElem?_eq_getElem ht] at he
  exact (sort_nodup U (· ≤ ·)).getElem_inj_iff.mp he

theorem count (h : b*b ≤ U.card) (S : VSet) :
    (listFor U b t S).length ≤ S.card.choose t := by
  have e : (slots U b S).card ≤ S.card :=
    card_le_card_of_injOn (atPos U) (fun _ hi => (mem_filter.mp hi).2)
      ((pos_inj h).mono (by intro i hi; exact (mem_filter.mp hi).1))
  simp only [listFor,List.length_map,rows,length_sort]
  exact (card_filter_le _ _).trans (by rw [card_powersetCard]; exact Nat.choose_le_choose t e)

theorem listed (hb : 0 < b) {w : Word} (hw : w ∈ listFor U b t S) : Valid b t w := by
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hm,hd⟩ := mem_filter.mp (mem_rows.mp hT)
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hm
  have hl : (event b T).length = t := by simp [event,ordered,he]
  refine ⟨hl,hl.le,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have h := mem_range.mp (mem_filter.mp (hs (by simpa [ordered] using hi))).1
    exact ⟨(Nat.div_lt_iff_lt_mul hb).mpr h,Nat.mod_lt _ hb⟩
  · apply List.pairwise_map.mpr
    apply (sort_nodup T (· ≤ ·)).pairwise_of_forall_ne
    intro i hi j hj hn he
    exact hn (hd _ (mem_sort _ |>.mp hi) _ (mem_sort _ |>.mp hj) he)

theorem chosen {a : Coloring} (hb : 0 < b) (ha : ∀ i, a i < b) :
    indices b a ⊆ range (b*b) ∧ (indices b a).card = b ∧
    ∀ i ∈ indices b a, i / b < b ∧ b*(i/b)+a (i/b) = i ∧ a (i/b) = i%b := by
  have div (j : ℕ) : (b*j+a j)/b = j := by rw [Nat.mul_add_div hb,Nat.div_eq_of_lt (ha j),Nat.add_zero]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mp (by rw [div]; exact mem_range.mp hj))
  · unfold indices
    rw [card_image_of_injOn,card_range]
    intro i _ j _ he
    exact (div i).symm.trans ((congrArg (· / b) he).trans (div j))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [div,Nat.mul_add_mod,Nat.mod_eq_of_lt (ha j)]
    exact ⟨mem_range.mp hj,rfl,rfl⟩

theorem sparse (h : b*b ≤ U.card) (hb : 0 < b)
    (hs : (ss.flatMap (listFor U b t)).length < b^t) :
    free U b t ss ⊆ U ∧ (free U b t ss).card = b ∧
    ∀ S ∈ ss, (S ∩ free U b t ss).card < t := by
  let ds := ss.flatMap (listFor U b t)
  let a := paint b ds b
  have hv : ∀ w ∈ ds, Valid b t w := by
    intro w hw
    obtain ⟨_,_,he⟩ := List.mem_flatMap.mp hw
    exact listed hb he
  obtain ⟨ha,havoid⟩ := safe hb hv hs
  obtain ⟨hi,hc,he⟩ := chosen hb ha
  change (indices b a).image (atPos U) ⊆ U ∧ _ ∧ _
  refine ⟨image_subset_iff.mpr fun _ hx => pos_mem h (hi hx),
    (card_image_of_injOn ((pos_inj h).mono (show (indices b a : Set ℕ) ⊆ _ from hi))).trans hc,?_⟩
  intro S hm
  let Z := indices b a ∩ slots U b S
  have hz : S ∩ free U b t ss ⊆ Z.image (atPos U) := by
    intro v hv
    obtain ⟨hv,hh⟩ := mem_inter.mp hv
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨i,mem_inter.mpr ⟨hi',mem_filter.mpr ⟨hi hi',hv⟩⟩,rfl⟩
  by_contra! hx
  obtain ⟨T,hT⟩ := powersetCard_nonempty.mpr (hx.trans ((card_le_card hz).trans card_image_le))
  obtain ⟨ht,ht'⟩ := mem_powersetCard.mp hT
  have hp (i) (h : i ∈ T) := he i (mem_inter.mp (ht h)).1
  have hd : separated b T := by
    intro i hu j hv heq
    exact ((hp i hu).2.1.symm.trans (by rw [heq])).trans (hp j hv).2.1
  apply havoid (event b T) (List.mem_flatMap.mpr ⟨S,hm,List.mem_map.mpr
    ⟨T,mem_rows.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨fun _ h => (mem_inter.mp (ht h)).2,ht'⟩,hd⟩),rfl⟩⟩)
  intro x hx
  obtain ⟨i,hj,rfl⟩ := List.mem_map.mp hx
  exact (hp i ((mem_sort _).mp hj)).2.2

theorem budget (h : b*b ≤ U.card) (t : ℕ) (ss : List VSet) :
    (ss.flatMap (listFor U b t)).length ≤ (ss.map fun S => S.card.choose t).sum := by
  induction ss with
  | nil => simp
  | cons S l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.length_append,List.sum_cons]
    exact Nat.add_le_add (count h S) ih

theorem select (h : b*b ≤ U.card) (hb : 0 < b)
    (hs : (ss.map fun S => S.card.choose t).sum < b^t) :
    free U b t ss ⊆ U ∧ (free U b t ss).card = b ∧
      ∀ S ∈ ss, (S ∩ free U b t ss).card < t :=
  sparse h hb ((budget h t ss).trans_lt hs)

end Blocks

end FeasibleLowerBounds.Parity
