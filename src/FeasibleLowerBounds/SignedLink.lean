module
public import FeasibleLowerBounds.Select

/-! Lemma 2.3. Signed links use the original literal keys and disjointness after projection to variables. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

abbrev Bits := ℕ → Bool

def vars (S : VSet) := S.image (· / 2)
def touch (D : Family) := D.biUnion vars
def Fit (U : VSet) (r : ℕ) (S : VSet) :=
  S.card ≤ r ∧ vars S ⊆ U ∧ Set.InjOn (· / 2 : ℕ → ℕ) S

def Narrow (U : VSet) (r : ℕ) (F : Family) := ∀ S ∈ F, Fit U r S

variable {r t P A : ℕ} {U S : VSet} {F : Family}

theorem fit_sub {T : VSet} (h : Fit U r S) (hs : T ⊆ S) : Fit U r T :=
  ⟨(card_le_card hs).trans h.1, (image_mono (· / 2) hs).trans h.2.1, h.2.2.mono hs⟩

theorem touch_le (h : Narrow U r F) : (touch F).card ≤ F.card*r :=
  card_biUnion_le_card_mul _ _ _ fun S hs => card_image_le.trans (h S hs).1

theorem store (h : Narrow U r F) (hl : Links A F) (ha : 0 < A) :
    F.card ≤ storage r A := by
  have hc := cover (s := F) (range (r+1)) (fun t => link F t ∅) (A^r)
    (fun t ht => (layer_size hl t).trans (Nat.pow_le_pow_right ha
      (Nat.le_of_lt_succ (mem_range.mp ht))))
    (fun S hs => ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le (h S hs).1),
      mem_link.mpr ⟨hs,rfl,empty_subset _⟩⟩)
  simpa [storage] using hc

namespace Signed

theorem greedy_next (hr : 0 < r) (ht : t ≤ r)
    (hv : (2*r*P)^(t-U.card) < (link F t U).card)
    (hmax : ∀ v ∉ U, (link F t (insert v U)).card ≤ (2*r*P)^(t-U.card-1))
    {D : Family} (hd : D ⊆ link F t U) (hj : D.card < P) :
    ∃ S ∈ link F t U, S ∉ D ∧ ∀ T ∈ D, Disjoint (vars (S \ U)) (vars (T \ U)) := by
  let W := D.biUnion (fun S => vars (S \ U))
  let X := (W.biUnion fun i => ({2*i,2*i+1} : VSet)) \ U
  have hw : W.card < r*P := by
    apply (card_biUnion_le_card_mul D _ r ?_).trans_lt
    · rw [Nat.mul_comm r]
      exact Nat.mul_lt_mul_of_pos_right hj hr
    · intro S hs
      exact card_image_le.trans ((card_le_card sdiff_subset).trans
        (((mem_link.mp (hd hs)).2.1).le.trans ht))
  have hx : X.card ≤ 2*r*P := by
    apply (card_le_card sdiff_subset).trans
    apply (card_biUnion_le_card_mul W _ 2 ?_).trans
    · rw [Nat.mul_comm W.card,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hw.le
    · intro i _
      exact (card_insert_le _ _).trans (by simp)
  have fresh : ∃ S ∈ link F t U, Disjoint (vars (S \ U)) W := by
    by_contra! h
    apply hv.not_ge
    apply (cover X (fun v => link F t (insert v U)) ((2*r*P)^(t-U.card-1)) ?_ ?_).trans
    · have hg : 0 < t-U.card := Nat.sub_pos_of_lt (gap hv)
      apply (Nat.mul_le_mul_right _ hx).trans
      rw [Nat.mul_comm,← pow_succ,Nat.sub_add_cancel hg]
    · exact fun v hv => hmax v (mem_sdiff.mp hv).2
    · intro S hs
      obtain ⟨i,hi,hiW⟩ := not_disjoint_iff.mp (h S hs)
      obtain ⟨v,hm,rfl⟩ := mem_image.mp hi
      obtain ⟨hm',he,hu⟩ := mem_link.mp hs
      refine ⟨v,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hiW,?_⟩,(mem_sdiff.mp hm).2⟩,
        mem_link.mpr ⟨hm',he,insert_subset (mem_sdiff.mp hm).1 hu⟩⟩
      simp only [mem_insert,mem_singleton]
      omega
  obtain ⟨S,hs,dis⟩ := fresh
  have hnew : S ∉ D := by
    intro hm
    obtain ⟨_,he,hu⟩ := mem_link.mp hs
    have hp : 0 < (S \ U).card := by
      rw [card_sdiff_of_subset hu,he]
      exact Nat.sub_pos_of_lt (gap hv)
    obtain ⟨v,hv⟩ := card_pos.mp hp
    have h : v/2 ∈ vars (S \ U) := mem_image_of_mem _ hv
    exact disjoint_left.mp dis h (mem_biUnion.mpr ⟨S,hm,h⟩)
  exact ⟨S,hs,hnew,fun T hT => dis.mono_right (show vars (T \ U) ⊆ W from
    fun _ hv => mem_biUnion.mpr ⟨T,hT,hv⟩)⟩

def options (D : Family) (U : VSet) (L : Family) :=
  L.filter fun S => S ∉ D ∧ ∀ T ∈ D, Disjoint (vars (S \ U)) (vars (T \ U))

def greedy (L : Family) (U : VSet) : ℕ → Family
  | 0 => ∅
  | j+1 =>
    let D := greedy L U j
    insert (firstRow (options D U L)) D

theorem greedy_spec (hr : 0 < r) (ht : t ≤ r)
    (hw : worst (2*r*P) F = some (t,U)) (j : ℕ) (hj : j ≤ P) :
    let D := greedy (link F t U) U j
    D ⊆ link F t U ∧ D.card = j ∧ (D : Set VSet).PairwiseDisjoint (fun S => vars (S \ U)) := by
  induction j with
  | zero => exact ⟨empty_subset _,rfl,by simp [greedy]⟩
  | succ j ih =>
    obtain ⟨hd,hc,hdis⟩ := ih (by omega)
    obtain ⟨hv,hmax⟩ := worst_spec hw
    have hne : (options (greedy (link F t U) U j) U (link F t U)).Nonempty := by
      obtain ⟨S,hs,hn,hh⟩ := greedy_next hr ht hv hmax hd (by omega)
      exact ⟨S,mem_filter.mpr ⟨hs,hn,hh⟩⟩
    obtain ⟨hs,hn,hh⟩ := mem_filter.mp (first_mem hne)
    simp only [greedy]
    refine ⟨insert_subset hs hd,by erw [card_insert_of_notMem hn,hc],?_⟩
    rw [coe_insert]
    intro X hx Y hy hne
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact (hne rfl).elim
    · exact hh _ hy
    · exact (hh _ hx).symm
    · exact hdis hx hy hne

end Signed

end FeasibleLowerBounds.Parity
