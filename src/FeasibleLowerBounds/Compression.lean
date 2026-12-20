module
public import FeasibleLowerBounds.Links

/-! Lemma 3.3, unsigned case. A maximal violating link supplies disjoint petals by a bounded greedy scan. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


structure Flower where
  core : VSet
  rows : Family
  h : ℕ

def Legal (n r P : ℕ) (f : Flower) :=
  f.core.card + f.h ≤ r ∧ 0 < f.h ∧ f.rows.card = P ∧
    (∀ S ∈ f.rows, f.core ⊆ S ∧ S ⊆ range n ∧ (S \ f.core).card = f.h) ∧
    (f.rows : Set VSet).PairwiseDisjoint (fun S => S \ f.core)

def rainbow (a : Color) (S : VSet) := Set.InjOn a S
def Happy (a : Color) (f : Flower) :=
  rainbow a f.core → ∃ S ∈ f.rows, rainbow a S

def Pos (K : VSet) (F : Family) := ∃ S ∈ F, S ⊆ K
def Neg (a : Color) (F : Family) := ∃ S ∈ F, rainbow a S

def norm (S : VSet) : VSet := if S.card = 1 then ∅ else S

theorem norm_sub (U : VSet) : norm U ⊆ U := by
  unfold norm
  split <;> simp

theorem rainbow_norm {a : Color} {U : VSet} (h : rainbow a (norm U)) : rainbow a U := by
  by_cases hu : U.card = 1
  · obtain ⟨v,rfl⟩ := card_eq_one.mp hu
    intro x hx y hy _
    simpa using (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  · simpa only [norm,ite_eq_right hu] using h

variable {n r A P t : ℕ} {U : VSet} {F : Family}

theorem violation_nonempty (h : A^(t-U.card) < (link F t U).card) :
    ∃ S ∈ F, S.card = t ∧ U ⊆ S := by
  obtain ⟨S,hs⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
  exact ⟨S,mem_link.mp hs⟩

theorem gap (h : A^(t-U.card) < (link F t U).card) : U.card < t := by
  by_contra! hu
  have he : ∀ S ∈ link F t U, U = S := by
    intro S hs
    obtain ⟨_,ht,hs'⟩ := mem_link.mp hs
    exact eq_of_subset_of_card_le hs' (ht.le.trans hu)
  rw [Nat.sub_eq_zero_of_le hu,pow_zero] at h
  exact h.not_ge (card_le_one.mpr fun S hs T ht => (he S hs).symm.trans (he T ht))

theorem maximal_link (h : ¬ Links A F) :
    ∃ t U, A^(t-U.card) < (link F t U).card ∧
      ∀ v ∉ U, (link F t (insert v U)).card ≤ A^(t-U.card-1) := by
  unfold Links at h
  push Not at h
  obtain ⟨t,V,hv⟩ := h
  let candidates := (F.biUnion fun S => S.powerset).filter
    (fun U => A^(t-U.card) < (link F t U).card)
  have mem (U : VSet) : U ∈ candidates ↔ A^(t-U.card) < (link F t U).card := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨S,hs,_,hu⟩ := violation_nonempty h
    exact mem_biUnion.mpr ⟨S,hs,mem_powerset.mpr hu⟩
  obtain ⟨U,hu,hmax⟩ := candidates.exists_max_image card ⟨V,(mem V).mpr hv⟩
  refine ⟨t,U,(mem U).mp hu,fun v hout => ?_⟩
  have hc := card_insert_of_notMem hout
  by_contra! hbad
  have hh : insert v U ∈ candidates := by
    rw [mem,hc,← Nat.sub_sub]
    exact hbad
  exact (Nat.lt_succ_self _).not_ge (hc ▸ hmax _ hh)

theorem greedy_next (hr : 0 < r) (ht : t ≤ r)
    (hv : (r*P)^(t-U.card) < (link F t U).card)
    (hmax : ∀ v ∉ U, (link F t (insert v U)).card ≤ (r*P)^(t-U.card-1))
    {D : Family} (hd : D ⊆ link F t U) (hj : D.card < P) :
    ∃ S ∈ link F t U, S ∉ D ∧ ∀ T ∈ D, Disjoint (S \ U) (T \ U) := by
  let W := D.biUnion (fun S => S \ U)
  have hw : W.card < r*P := by
    apply (card_biUnion_le_card_mul D _ r ?_).trans_lt
    · rw [Nat.mul_comm r]
      exact Nat.mul_lt_mul_of_pos_right hj hr
    · intro S hs
      exact (card_le_card sdiff_subset).trans (((mem_link.mp (hd hs)).2.1).le.trans ht)
  have fresh : ∃ S ∈ link F t U, Disjoint (S \ U) W := by
    by_contra! h
    apply hv.not_ge
    apply (cover W (fun v => link F t (insert v U)) ((r*P)^(t-U.card-1)) ?_ ?_).trans
    · have hg : 0 < t-U.card := Nat.sub_pos_of_lt (gap hv)
      apply (Nat.mul_le_mul_right _ hw.le).trans
      rw [Nat.mul_comm,← pow_succ,Nat.sub_add_cancel hg]
    · intro v hW
      obtain ⟨_,_,hs⟩ := mem_biUnion.mp hW
      exact hmax v (mem_sdiff.mp hs).2
    · intro S hs
      obtain ⟨v,hv',hvW⟩ := not_disjoint_iff.mp (h S hs)
      obtain ⟨hm,he,hu⟩ := mem_link.mp hs
      exact ⟨v,hvW,mem_link.mpr ⟨hm,he,insert_subset (mem_sdiff.mp hv').1 hu⟩⟩
  obtain ⟨S,hs,dis⟩ := fresh
  have hnew : S ∉ D := by
    intro hm
    obtain ⟨_,he,hu⟩ := mem_link.mp hs
    have hp : 0 < (S \ U).card := by
      rw [card_sdiff_of_subset hu,he]
      exact Nat.sub_pos_of_lt (gap hv)
    obtain ⟨v,hv⟩ := card_pos.mp hp
    exact disjoint_left.mp dis hv (mem_biUnion.mpr ⟨S,hm,hv⟩)
  exact ⟨S,hs,hnew,fun T hT => dis.mono_right (show T \ U ⊆ W from fun v hv => mem_biUnion.mpr ⟨T,hT,hv⟩)⟩

theorem choose_rows (hr : 0 < r) (ht : t ≤ r)
    (hv : (r*P)^(t-U.card) < (link F t U).card)
    (hmax : ∀ v ∉ U, (link F t (insert v U)).card ≤ (r*P)^(t-U.card-1))
    (j : ℕ) (hj : j ≤ P) :
    ∃ D ⊆ link F t U, D.card = j ∧ (D : Set VSet).PairwiseDisjoint (fun S => S \ U) := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨D,hd,hc,hdis⟩ := ih (by omega)
    obtain ⟨S,hs,hnew,hsep⟩ := greedy_next hr ht hv hmax hd (by omega)
    refine ⟨insert S D,insert_subset hs hd,by rw [card_insert_of_notMem hnew,hc],?_⟩
    rw [coe_insert]
    intro X hx Y hy hne
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact (hne rfl).elim
    · exact hsep _ hy
    · exact (hsep _ hx).symm
    · exact hdis hx hy hne


theorem compress (hr : 0 < r) (hf : Bounded n r F) (h : ¬ Links (r*P) F) :
    ∃ f : Flower, Legal n r P f ∧ f.rows ⊆ F := by
  obtain ⟨t,U,hv,hmax⟩ := maximal_link h
  obtain ⟨S,hs,he,_⟩ := violation_nonempty hv
  have ht := he.symm.le.trans (hf S hs).2.1
  obtain ⟨D,hd,hc,hdis⟩ := choose_rows hr ht hv hmax P le_rfl
  have hlt := gap hv
  refine ⟨⟨U,D,t-U.card⟩,⟨?_,Nat.sub_pos_of_lt hlt,hc,?_,hdis⟩,
    fun _ hT => (mem_link.mp (hd hT)).1⟩
  · change U.card + (t-U.card) ≤ r
    omega
  · intro T hT
    obtain ⟨hm,he',hu⟩ := mem_link.mp (hd hT)
    exact ⟨hu,(hf T hm).1,(card_sdiff_of_subset hu).trans (by rw [he'])⟩

def replace (F : Family) (f : Flower) := insert (norm f.core) (F \ f.rows)

theorem replace_smaller {f : Flower} (hp : 2 ≤ P) (h : Legal n r P f) (sub : f.rows ⊆ F) :
    (replace F f).card < F.card := by
  have h₁ := card_sdiff_add_card_eq_card sub
  have h₂ := h.2.2.1
  apply (card_insert_le _ _).trans_lt
  omega

theorem replace_bounded {f : Flower} (hp : 2 ≤ P) (h : Legal n r P f)
    (hf : Bounded n r F) : Bounded n r (replace F f) := by
  obtain ⟨S,hs⟩ := card_pos.mp (show 0 < f.rows.card by rw [h.2.2.1]; omega)
  obtain ⟨hu,hs',_⟩ := h.2.2.2.1 S hs
  intro T ht
  rcases mem_insert.mp ht with rfl|ht
  · have hb := h.1
    refine ⟨(norm_sub _).trans (hu.trans hs'), (card_le_card (norm_sub _)).trans
      (by omega), ?_⟩
    unfold norm
    split <;> simp_all only [card_empty,Nat.zero_ne_one,ne_eq,not_false_eq_true]
  · exact hf _ (mem_sdiff.mp ht).1

theorem replace_pos {f : Flower} {K : VSet} (h : Legal n r P f)
    (hp : Pos K F) : Pos K (replace F f) := by
  obtain ⟨S,hs,hk⟩ := hp
  by_cases hm : S ∈ f.rows
  · exact ⟨_,mem_insert_self _ _,(norm_sub _).trans ((h.2.2.2.1 _ hm).1.trans hk)⟩
  · exact ⟨S,mem_insert_of_mem (mem_sdiff.mpr ⟨hs,hm⟩),hk⟩

theorem replace_neg {a : Color} {f : Flower} (sub : f.rows ⊆ F)
    (ok : Happy a f) (h : Neg a (replace F f)) : Neg a F := by
  obtain ⟨S,hs,hc⟩ := h
  rcases mem_insert.mp hs with rfl|hs
  · obtain ⟨T,ht,hr⟩ := ok (rainbow_norm hc)
    exact ⟨T,sub ht,hr⟩
  · exact ⟨_,(mem_sdiff.mp hs).1,hc⟩

/-- Every compression is recorded exactly once. Forward simulation is
unconditional for positive tests. Backward simulation uses the recorded cores. -/
structure Reduction (n r P : ℕ) (start : Family) where
  family : Family
  log : List Flower
  bounded : Bounded n r family
  links : Links (r*P) family
  length : log.length + family.card ≤ start.card
  legal : ∀ f ∈ log, Legal n r P f
  pos : ∀ K, Pos K start → Pos K family
  neg : ∀ a, (∀ f ∈ log, Happy a f) → Neg a family → Neg a start

theorem reduce_exists {F : Family} (hr : 0 < r) (hp : 2 ≤ P) (hf : Bounded n r F) :
    Nonempty (Reduction n r P F) := by
  by_cases h : Links (r*P) F
  · exact ⟨⟨F,[],hf,h,by simp,by simp,fun _ h => h,fun _ _ h => h⟩⟩
  obtain ⟨f,hf',sub⟩ := compress hr hf h
  have hs := replace_smaller hp hf' sub
  obtain ⟨d⟩ := reduce_exists hr hp (replace_bounded hp hf' hf)
  refine ⟨⟨d.family,f :: d.log,d.bounded,d.links,?_,?_,
    fun K p => d.pos K (replace_pos hf' p),?_⟩⟩
  · have := d.length
    rw [List.length_cons]
    omega
  · simpa only [List.forall_mem_cons] using And.intro hf' d.legal
  · intro a ha p
    exact replace_neg sub (ha f (.head _)) (d.neg a (fun g hg => ha _ (.tail _ hg)) p)
termination_by F.card

end FeasibleLowerBounds
