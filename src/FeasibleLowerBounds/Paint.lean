module
public import FeasibleLowerBounds.Select
public import FeasibleLowerBounds.Coloring

/-! §5.3. Removing petals that touch the reserved vertices and compiling all core requests. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


namespace CC
open CliqueColoring
abbrev Spec := CliqueColoring.Flower
end CC

variable {r n p u : ℕ} {fixed : VSet} {f : Flower}

def avail (fixed : VSet) (f : Flower) :=
  f.rows.filter fun S => ¬ ¬ Disjoint (S \ f.core) fixed

def reserve (fixed : VSet) (p : ℕ) (f : Flower) :=
  ((rows (avail fixed f)).take p).toFinset

@[simp] theorem ordered_mem {v : ℕ} {S : VSet} : v ∈ ordered S ↔ v ∈ S := mem_sort _

@[simp] theorem ordered_length (S : VSet) : (ordered S).length = S.card := length_sort _
theorem ordered_nodup (S : VSet) : (ordered S).Nodup := sort_nodup _ _

theorem free_rows (hf : Legal n r (p+r) f) (hs : fixed.card ≤ r) :
    reserve fixed p f ⊆ f.rows ∧ (reserve fixed p f).card = p ∧
      ∀ S ∈ reserve fixed p f, Disjoint (S \ f.core) fixed := by
  let bad (S : VSet) := ¬Disjoint (S \ f.core) fixed
  have hb : (f.rows.filter bad).card ≤ fixed.card := by
    let hit (v : ℕ) := f.rows.filter fun S => v ∈ S \ f.core
    have hsmall (v : ℕ) (_ : v ∈ fixed) : (hit v).card ≤ 1 := by
      apply card_le_one.mpr
      intro S hs T ht
      obtain ⟨hS,hv⟩ := mem_filter.mp hs
      obtain ⟨hT,hw⟩ := mem_filter.mp ht
      by_contra hne
      exact disjoint_left.mp (hf.2.2.2.2 hS hT hne) hv hw
    apply (cover fixed hit 1 hsmall ?_).trans (by simp)
    intro S hS
    obtain ⟨hS,hn⟩ := mem_filter.mp hS
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hn
    exact ⟨v,hv',mem_filter.mpr ⟨hS,hv⟩⟩
  have h : p ≤ (f.rows.filter (fun S => ¬ bad S)).card := by
    have := card_filter_add_card_filter_not (s := f.rows) bad
    have := hf.2.2.1
    omega
  have hB : reserve fixed p f ⊆ avail fixed f := by
    intro S hS
    exact mem_rows.mp (List.take_subset p _ (List.mem_toFinset.mp hS))
  have hc : (reserve fixed p f).card = p := by
    change p ≤ (avail fixed f).card at h
    rw [reserve,rows,List.toFinset_card_of_nodup ((sort_nodup (avail fixed f) precedes).take (i := p)),
      List.length_take,length_sort,min_eq_left h]
  exact ⟨fun _ h => (mem_filter.mp (hB h)).1,hc,
    fun _ h => not_not.mp (mem_filter.mp (hB h)).2⟩

theorem rainbow_list {a : Color} {S : VSet} :
    CliqueColoring.rainbow a (ordered S) ↔ rainbow a S := by
  rw [CliqueColoring.rainbow,List.nodup_map_iff_inj_on (ordered_nodup S)]
  simp only [ordered_mem]
  exact ⟨fun h _ hx _ hy => h _ hx _ hy,fun h _ hx _ hy => h hx hy⟩

def honors (a : Color) (g : CC.Spec) :=
  CliqueColoring.rainbow a g.core → ∃ s ∈ g.petals, CliqueColoring.rainbow a (g.core ++ s)

def request (fixed : VSet) (p : ℕ) (f : Flower) : CC.Spec :=
  ⟨ordered f.core,f.h,(rows (reserve fixed p f)).map (fun S => ordered (S \ f.core))⟩

theorem prepare (hf : Legal n r (p+r) f) (hs : fixed.card ≤ r) :
    CliqueColoring.legal r n p (ordered fixed) (request fixed p f) ∧
      ∀ a, honors a (request fixed p f) → Happy a f := by
  obtain ⟨hB,hc,hclean⟩ := free_rows hf hs
  let B := reserve fixed p f
  let petal (S : VSet) := ordered (S \ f.core)
  let g : CC.Spec := ⟨(ordered f.core),f.h,(rows B).map petal⟩
  change CliqueColoring.legal r n p (ordered fixed) g ∧ ∀ a, honors a g → Happy a f
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simpa only [g,ordered_length] using hf.1
  · simp [g,rows,B,hc]
  · intro s hs
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hs
    have hm := mem_rows.mp hS
    obtain ⟨_,hn,hh⟩ := hf.2.2.2.1 S (hB hm)
    refine ⟨(ordered_length _).trans hh,ordered_nodup _,fun v hv => ?_⟩
    have hw : v ∈ S \ f.core := ordered_mem.mp hv
    exact ⟨mem_range.mp (hn (mem_sdiff.mp hw).1),fun h =>
      disjoint_left.mp (hclean S hm) hw (ordered_mem.mp h)⟩
  · apply List.pairwise_map.mpr
    apply (sort_nodup B precedes).pairwise_of_forall_ne
    intro S hS T hT hne v hv hw
    have hdis := hf.2.2.2.2 (hB (mem_rows.mp hS)) (hB (mem_rows.mp hT)) hne
    exact disjoint_left.mp hdis (ordered_mem.mp hv) (ordered_mem.mp hw)
  · intro a ha hr
    obtain ⟨s,hs,hs'⟩ := ha (rainbow_list.mpr hr)
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hs
    have hm := hB (mem_rows.mp hS)
    have sub := (hf.2.2.2.1 S hm).1
    have eq : ∀ v, v ∈ (ordered f.core) ++ petal S ↔ v ∈ S := by
      intro v
      simp only [List.mem_append,petal,ordered_mem,mem_sdiff]
      by_cases hv : v ∈ f.core
      · simp [hv,sub hv]
      · simp [hv]
    have nodup : ((ordered f.core) ++ petal S).Nodup := by
      refine List.nodup_append.mpr ⟨ordered_nodup _,ordered_nodup _,?_⟩
      rintro v hv _ hw rfl
      exact (mem_sdiff.mp (ordered_mem.mp hw)).2 (ordered_mem.mp hv)
    have hinj := (List.nodup_map_iff_inj_on nodup).mp hs'
    exact ⟨S,hm,fun x hx y hy => hinj x ((eq x).mpr hx) y ((eq y).mpr hy)⟩

def assign (n r u : ℕ) (fixed : VSet) (log : List Flower) : Color :=
  CliqueColoring.paintTable r n (log.map (request fixed (r^r*u))) (ordered fixed)
    (fun v => (ordered fixed).idxOf v)

theorem assign_ok (log : List Flower) (hr : 2 ≤ r)
    (hl : ∀ f ∈ log, Legal n r (r^r*u+r) f) (hs : fixed.card ≤ r)
    (small : log.length * r^r < 2^u) :
    let a := assign n r u fixed log
    (∀ i, a i < r) ∧ rainbow a fixed ∧ ∀ f ∈ log, Happy a f := by
  let gs := log.map (request fixed (r^r*u))
  have he : gs.length = log.length := List.length_map _
  have hgs : ∀ g ∈ gs, CliqueColoring.legal r n (r^r*u) (ordered fixed) g := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact (prepare (hl f hf) hs).1
  let preset (v : ℕ) := (ordered fixed).idxOf v
  have hv (v : ℕ) (h : v ∈ (ordered fixed)) : preset v < r :=
    (List.idxOf_lt_length_iff.mpr h).trans_le (by simpa)
  have hout : CliqueColoring.rainbow preset (ordered fixed) :=
    (List.nodup_map_iff_inj_on (ordered_nodup fixed)).mpr
      (fun _ hx _ _ => (List.idxOf_inj hx).mp)
  have hQ : 2 ≤ r^r := hr.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨hc,hrb,hf⟩ := CliqueColoring.simultaneous gs (ordered fixed) preset
    (by omega) hQ hv hout hgs (by rwa [he])
  simp only [assign,CliqueColoring.paintTable_eq]
  exact ⟨hc,rainbow_list.mp hrb,fun f h =>
    (prepare (hl f h) hs).2 _ (hf _ (List.mem_map.mpr ⟨f,h,rfl⟩))⟩

theorem paint (log : List Flower) (hr : 2 ≤ r)
    (hl : ∀ f ∈ log, Legal n r (r^r*u+r) f) (hs : fixed.card ≤ r)
    (small : log.length * r^r < 2^u) :
    ∃ a : Color, (∀ i, a i < r) ∧ rainbow a fixed ∧ ∀ f ∈ log, Happy a f :=
  ⟨_,assign_ok log hr hl hs small⟩

end FeasibleLowerBounds
