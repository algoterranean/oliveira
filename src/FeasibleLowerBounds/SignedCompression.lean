module
public import FeasibleLowerBounds.SignedLink

/-! A logged compressor and an independent replay check. The verifier accepts any valid choices of petals. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace Signed

structure Step where
  key : VSet
  group : Family

structure Log where
  out : Family
  steps : List Step

def applyStep (F : Family) (s : Step) := insert s.key (F \ s.group)

def Ok (F : Family) (P : ℕ) (s : Step) :=
  s.group ⊆ F ∧ s.group.card = P ∧ (∀ T ∈ s.group, s.key ⊂ T) ∧
  ∀ S ∈ s.group, ∀ T ∈ s.group, S ≠ T →
    Disjoint (vars (S \ s.key)) (vars (T \ s.key))

instance (F P s) : Decidable (Ok F P s) := by unfold Ok; infer_instance

def replay (P : ℕ) (F : Family) : List Step → Option Family
  | [] => some F
  | s::l => if Ok F P s then replay P (applyStep F s) l else none

def check (r P : ℕ) (F : Family) (l : Log) : Bool :=
  decide (replay P F l.steps = some l.out) && (worst (2*r*P) l.out).isNone

def scan (r P : ℕ) (F : Family) : ℕ → Log
  | 0 => ⟨F,[]⟩
  | n+1 =>
    match worst (2*r*P) F with
    | none => ⟨F,[]⟩
    | some (t,U) =>
      let s : Step := ⟨U,greedy (link F t U) U P⟩
      let d := scan r P (applyStep F s) n
      ⟨d.out,s::d.steps⟩

def compress (r P : ℕ) (F : Family) := scan r P F F.card

variable {r P : ℕ} {F : Family} {U : VSet} {s : Step}

theorem update (hp : 2 ≤ P) (hf : Narrow U r F) (h : Ok F P s) :
    Narrow U r (applyStep F s) ∧ (applyStep F s).card < F.card := by
  constructor
  · intro X hx
    rcases mem_insert.mp hx with rfl|hx
    · obtain ⟨T,ht⟩ := card_pos.mp (show 0 < s.group.card by rw [h.2.1]; omega)
      exact fit_sub (hf T (h.1 ht)) (h.2.2.1 T ht).1
    exact hf _ (mem_sdiff.mp hx).1
  · have h₁ := card_sdiff_add_card_eq_card h.1
    have h₂ := h.2.1
    exact (card_insert_le _ _).trans_lt (by omega)

theorem scan_ok (hr : 0 < r) (hp : 2 ≤ P) (hf : Narrow U r F) (n : ℕ) (hn : F.card ≤ n) :
    check r P F (scan r P F n) = true := by
  induction n generalizing F with
  | zero =>
    have he : F = ∅ := card_eq_zero.mp (by omega)
    subst F
    simp [check,scan,replay,worst,violations,keys,rows]
  | succ n ih =>
    unfold check
    rw [scan]
    split
    · rename_i e
      simp [replay,e]
    · rename_i t X hw
      obtain ⟨T,hT,he,_⟩ := violation_nonempty (worst_spec hw).1
      have ht := he.symm.le.trans (hf T hT).1
      obtain ⟨hd,hc,hdis⟩ := greedy_spec hr ht hw P le_rfl
      let s : Step := ⟨X,greedy (link F t X) X P⟩
      have ho : Ok F P s := by
        refine ⟨fun _ hx => (mem_link.mp (hd hx)).1,hc,?_,fun _ hx _ hy hn => hdis hx hy hn⟩
        intro T h
        obtain ⟨_,he',hu⟩ := mem_link.mp (hd h)
        exact ⟨hu,fun h' => (gap (worst_spec hw).1).not_ge (he' ▸ card_le_card h')⟩
      obtain ⟨hf',hs⟩ := update hp hf ho
      have e := ih hf' (by omega)
      simp only [check] at e
      dsimp [s] at ho
      simpa only [replay,ite_eq_left ho] using e

theorem verified (hr : 0 < r) (hp : 2 ≤ P) (hf : Narrow U r F) :
    check r P F (compress r P F) = true := scan_ok hr hp hf _ le_rfl

def holds (x : Bits) (T : VSet) := ∀ i ∈ T, x (i/2) = decide (i%2 = 1)
def accepts (x : Bits) (F : Family) := ∃ T ∈ F, holds x T
def hit (x : Bits) (s : Step) := ∃ T ∈ s.group, holds x (T \ s.key)
def petals (s : Step) := s.group.biUnion fun T => vars (T \ s.key)

def Legal (U : VSet) (r P : ℕ) (s : Step) :=
  Narrow U r s.group ∧ Ok s.group P s

theorem exact_step {x : Bits} (h : Ok F P s) (hh : hit x s) :
    accepts x (applyStep F s) ↔ accepts x F := by
  constructor
  · rintro ⟨T,hm,ht⟩
    rcases mem_insert.mp hm with rfl|hm
    · obtain ⟨T,hT,hv⟩ := hh
      refine ⟨T,h.1 hT,fun i hi => ?_⟩
      by_cases hx : i ∈ s.key
      · exact ht i hx
      exact hv i (mem_sdiff.mpr ⟨hi,hx⟩)
    exact ⟨T,(mem_sdiff.mp hm).1,ht⟩
  · rintro ⟨T,hm,ht⟩
    by_cases hx : T ∈ s.group
    · exact ⟨s.key,mem_insert_self ..,fun i hi => ht i ((h.2.2.1 T hx).1 hi)⟩
    exact ⟨T,mem_insert_of_mem (mem_sdiff.mpr ⟨hm,hx⟩),ht⟩

structure Correct (U : VSet) (r P : ℕ) (F : Family) (l : Log) : Prop where
  narrow : Narrow U r l.out
  links : Links (2*r*P) l.out
  length : l.steps.length + l.out.card ≤ F.card
  valid : ∀ s ∈ l.steps, Legal U r P s
  exactOn : ∀ x, (∀ s ∈ l.steps, hit x s) → (accepts x l.out ↔ accepts x F)

theorem checked (hp : 2 ≤ P) (hf : Narrow U r F) {l : Log}
    (hc : check r P F l = true) : Correct U r P F l := by
  rcases l with ⟨G,ss⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at hc
  obtain ⟨he,hg⟩ := hc
  have hl := clean hg
  clear hg
  induction ss generalizing F with
  | nil =>
    simp only [replay,Option.some.injEq] at he
    subst G
    exact ⟨hf,hl,by simp,by simp,fun _ _ => Iff.rfl⟩
  | cons s ss ih =>
    rw [replay] at he
    split at he
    · rename_i ho
      obtain ⟨hf',hd⟩ := update hp hf ho
      have h := ih hf' he
      refine ⟨h.narrow,hl,?_,?_,?_⟩
      · have := h.length
        simp only [List.length_cons] at *
        omega
      · rw [List.forall_mem_cons]
        exact ⟨⟨fun T ht => hf T (ho.1 ht),subset_refl _,ho.2⟩,h.valid⟩
      · intro x hx
        rw [List.forall_mem_cons] at hx
        exact (h.exactOn x hx.2).trans (exact_step ho hx.1)
    · contradiction

theorem correct (hr : 0 < r) (hp : 2 ≤ P) (hf : Narrow U r F) :
    Correct U r P F (compress r P F) := checked hp hf (verified hr hp hf)

end Signed

end FeasibleLowerBounds.Parity
