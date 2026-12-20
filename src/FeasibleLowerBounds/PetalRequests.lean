module
public import FeasibleLowerBounds.SignedCompression
public import FeasibleLowerBounds.SparseBlocks

/-! §3.3. Extract clean signed alternatives from the compression logs and fix all remaining active positions. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

def Extends (U : VSet) (a x : Bits) := ∀ i ∉ U, x i = a i

namespace Signed
open CliqueColoring

def cleanRows (R : VSet) (s : Step) :=
  s.group.filter fun T => Disjoint (vars (T \ s.key)) R

def word (T : VSet) : Word := (ordered T).map fun i => (i/2,i%2)

def request (R : VSet) (p : ℕ) (s : Step) : Request :=
  ((rows (cleanRows R s)).take p).map fun T => word (T \ s.key)

variable {U R : VSet} {n r P p u : ℕ} {s : Step}

theorem petal_bound (h : Legal U r P s) : (petals s).card ≤ P*r := by
  rw [← h.2.2.1]
  exact card_biUnion_le_card_mul _ _ _ fun T ht =>
    card_image_le.trans ((card_le_card sdiff_subset).trans (h.1 T ht).1)

theorem enough (h : Legal U r P s) (hp : p+r ≤ P) (hs : (petals s ∩ R).card ≤ r) :
    p ≤ (cleanRows R s).card := by
  let D := s.group \ cleanRows R s
  have bound : D.card ≤ (petals s ∩ R).card * 1 := by
    apply cover _ (fun i => D.filter fun T => i ∈ vars (T \ s.key))
    · intro i _
      apply card_le_one.mpr
      intro S hS T hT
      obtain ⟨hS,hv⟩ := mem_filter.mp hS
      obtain ⟨hT,hw⟩ := mem_filter.mp hT
      by_contra he
      exact disjoint_left.mp (h.2.2.2.2 S (mem_sdiff.mp hS).1 T
        (mem_sdiff.mp hT).1 he) hv hw
    · intro T ht
      obtain ⟨hm,hn⟩ := mem_sdiff.mp ht
      have hd : ¬ Disjoint (vars (T \ s.key)) R :=
        fun hh => hn (mem_filter.mpr ⟨hm,hh⟩)
      obtain ⟨i,hi,hr⟩ := not_disjoint_iff.mp hd
      exact ⟨i,mem_inter.mpr ⟨mem_biUnion.mpr ⟨T,hm,hi⟩,hr⟩,mem_filter.mpr ⟨ht,hi⟩⟩
  have hx : D.card + (cleanRows R s).card = P :=
    (card_sdiff_add_card_eq_card (filter_subset _ s.group)).trans h.2.2.1
  omega

theorem word_good {T : VSet} (h : Fit U r T) (hu : U ⊆ range n) :
    goodWord 2 r n (word T) := by
  refine ⟨by simpa [word,ordered] using h.1,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hi' : i ∈ T := (mem_sort _).mp hi
    exact ⟨mem_range.mp (hu (h.2.1 (mem_image_of_mem _ hi'))),Nat.mod_lt _ (by decide)⟩
  · apply List.pairwise_map.mpr
    apply (sort_nodup T _).pairwise_of_forall_ne
    exact fun _ ha _ hb hn he => hn (h.2.2 ((mem_sort _).mp ha) ((mem_sort _).mp hb) he)

theorem touched {i : ℕ} {T : VSet} (h : touches i (word T)) : i ∈ vars T := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact mem_image_of_mem _ ((mem_sort _).mp hv)

theorem request_good (h : Legal U r P s) (hu : U ⊆ range n)
    (hp : p+r ≤ P) (hs : (petals s ∩ R).card ≤ r) :
    good 2 r n p (request R p s) := by
  have hx {T} (ht : T ∈ (rows (cleanRows R s)).take p) :=
    (mem_filter.mp (mem_rows.mp (List.mem_of_mem_take ht))).1
  refine ⟨?_,?_,?_⟩
  · simp [request,rows,min_eq_left (enough h hp hs)]
  · intro x hw
    obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hw
    exact word_good (fit_sub (h.1 T (hx ht)) sdiff_subset) hu
  · intro i
    apply List.pairwise_map.mpr
    apply List.Nodup.pairwise_of_forall_ne
    · exact (sort_nodup _ precedes).sublist (List.take_sublist _ _)
    intro S hS T hT hn ha hb
    exact disjoint_left.mp (h.2.2.2.2 S (hx hS) T (hx hT) hn) (touched ha) (touched hb)

def setBits (n r u : ℕ) (U R : VSet) (ss : List Step) (a : Bits) : Bits :=
  let c := run 2 r (ss.map (request R (2^r*u))) n
  fun i => if i ∈ U then decide (c i = 1) else a i

def Frozen (R : VSet) (a : Bits) (s : Step) : Prop :=
  ∃ T ∈ s.group, Disjoint (vars (T \ s.key)) R ∧ holds a (T \ s.key)

instance (R a s) : Decidable (Frozen R a s) := by unfold Frozen holds; infer_instance

theorem Frozen.hit {a x : Bits} (h : Frozen R a s) (hx : Extends R a x) : Signed.hit x s := by
  obtain ⟨T,ht,hd,he⟩ := h
  refine ⟨T,ht,fun i hi => ?_⟩
  exact (hx _ (disjoint_left.mp hd (mem_image_of_mem (· / 2) hi))).trans (he i hi)

theorem freeze {ss : List Step} {a : Bits} (hr : 0 < r)
    (hu : U ⊆ range n) (hp : 2^r*u+r ≤ P)
    (hv : ∀ s ∈ ss, Legal U r P s) (hb : ∀ s ∈ ss, (petals s ∩ R).card ≤ r)
    (hn : ss.length < 2^u) :
    ∀ s ∈ ss, Frozen R (setBits n r u U R ss a) s := by
  let ds := ss.map (request R (2^r*u))
  have hd : ∀ d ∈ ds, good 2 r n (2^r*u) d := by
    intro d h
    obtain ⟨s,hm,rfl⟩ := List.mem_map.mp h
    exact request_good (hv s hm) hu hp (hb s hm)
  have hQ : 2 ≤ 2^r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have h := (covered (by decide) hQ hd (by simpa [ds] using hn)).2
  intro s hm
  obtain ⟨w,hw,he⟩ := h _ (List.mem_map_of_mem hm)
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hw
  obtain ⟨ht,hdis⟩ := mem_filter.mp (mem_rows.mp (List.mem_of_mem_take hT))
  refine ⟨T,ht,hdis,fun i hi => ?_⟩
  have hu' := ((hv s hm).1 T ht).2.1 (mem_image_of_mem (· / 2) (mem_sdiff.mp hi).1)
  have hval : run 2 r ds n (i/2) = i%2 := he (i/2,i%2)
    (List.mem_map.mpr ⟨i,(mem_sort _).mpr hi,rfl⟩)
  simp only [setBits,ite_eq_left hu']
  exact congrArg (fun j => decide (j = 1)) hval

theorem preserve {ss : List Step} {a x : Bits} (hr : 0 < r)
    (hu : U ⊆ range n) (hs : R ⊆ U) (hp : 2^r*u+r ≤ P)
    (hv : ∀ s ∈ ss, Legal U r P s) (hb : ∀ s ∈ ss, (petals s ∩ R).card ≤ r)
    (hn : ss.length < 2^u) (hx : Extends R (setBits n r u U R ss a) x) :
    Extends U a x ∧ ∀ s ∈ ss, hit x s := by
  constructor
  · intro i hi
    rw [hx i (fun he => hi (hs he))]
    simp [setBits,hi]
  · exact fun s hm => (freeze hr hu hp hv hb hn s hm).hit hx

end Signed

end FeasibleLowerBounds.Parity
