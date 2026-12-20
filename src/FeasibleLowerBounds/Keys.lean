module
public import FeasibleLowerBounds.Sets

/-! Bounded key enumeration and selection of a largest violating core. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


variable {γ : Type} {enc : γ ↪ Wd}

def subrows : ℕ → List ℕ → List VSet
  | 0, _ => [∅]
  | r+1, l =>
    let xs := subrows r l.tail
    xs ++ (l.take 1).flatMap (fun i => xs.map (insert i))

theorem subrows_spec (r : ℕ) (l : List ℕ) (hl : l.length ≤ r) (U : VSet) :
    U ∈ subrows r l ↔ U ⊆ l.toFinset := by
  induction r generalizing l U with
  | zero =>
    have : l = [] := by simpa using hl
    simp [this,subrows]
  | succ r ih =>
    cases l with
    | nil => simp [subrows,ih]
    | cons a l =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hl
      simp [subrows,ih l hl]
      constructor
      · rintro (h|⟨S,h,rfl⟩)
        · exact h.trans (subset_insert _ _)
        · exact insert_subset_insert a h
      · intro h
        by_cases ha : a ∈ U
        · exact Or.inr ⟨U.erase a,fun b hb =>
            (mem_insert.mp (h (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1,
            insert_erase ha⟩
        · exact Or.inl fun b hb => (mem_insert.mp (h hb)).resolve_left (by grind)

theorem subrowsFP (r : ℕ) : ComputableInPolyTime (subrows r)
    (encList encUnary) (encList vEnc) := by
  induction r with
  | zero => exact .const [∅]
  | succ r ih =>
    have ht := ih.comp (ComputableInPolyTime.listTail encUnary)
    have hi := (ComputableInPolyTime.id' (encIn := encList encUnary)).listTakeWithInput
      (.const 1)
    refine (ComputableInPolyTime.listAppend vEnc).comp (ht.prod
      (hi.flatMapWithInput (f := fun l i => (subrows r l.tail).map (insert i)) ?_))
    apply (ht.comp (.fst _ encUnary)).mapWithInput (f := fun p S => insert p.2 S)
    exact insertFP vertices ((ComputableInPolyTime.fst _ _).snd') (.snd _ _)

abbrev keyEnc := encProd encUnary vEnc

def candidates (r : ℕ) (F : Family) :=
  (rows F).flatMap fun S =>
    (rows (subrows r (ordered S)).toFinset).map fun U => (S.card,U)

theorem candidates_eq {r n : ℕ} {F : Family} (hf : Bounded n r F) :
    candidates r F = keys F := by
  apply List.flatMap_congr
  intro S hs
  have he : (subrows r (ordered S)).toFinset = S.powerset := by
    ext U
    rw [List.mem_toFinset,subrows_spec r _ (by rw [ordered_length]; exact (hf S
      (mem_rows.mp hs)).2.1),ordered,sort_toFinset,mem_powerset]
  rw [he]

theorem candidatesFP (r : ℕ) :
    ComputableInPolyTime (candidates r) fEnc (encList keyEnc) := by
  refine (listOf families).flatMapWithInput (f := fun _ S =>
    (rows (subrows r (ordered S)).toFinset).map fun U => (S.card,U)) ?_
  have hs := ComputableInPolyTime.snd fEnc vEnc
  have he := (listOf families).comp ((setOf families).comp
    ((subrowsFP r).comp ((listOf vertices).comp hs)))
  exact he.mapWithInput (f := fun p U => (p.2.card,U))
    (((cardFP vertices hs).comp (.fst _ _)).prod (.snd _ _))

theorem linkFP {f : γ → Family} {t : γ → ℕ} {u : γ → VSet}
    (hf : ComputableInPolyTime f enc fEnc) (ht : ComputableInPolyTime t enc encUnary)
    (hu : ComputableInPolyTime u enc vEnc) :
    ComputableInPolyTime (fun x => link (f x) (t x) (u x)) enc fEnc := by
  apply filterFP families hf (fun x S => S.card = t x ∧ u x ⊆ S)
  have hs := ComputableInPolyTime.snd enc vEnc
  have h₁ := cardFP vertices hs
  have h₂ := ht.comp (.fst enc vEnc)
  have h₃ := subsetFP vertices (hu.comp (.fst _ _)) hs
  simp only [Bool.decide_and]
  polytime

def above (A : ℕ) (F : Family) (p : ℕ × VSet) :=
  decide (A^(p.1-p.2.card) < (link F p.1 p.2).card)

theorem aboveFP : ComputableInPolyTime (fun p : (ℕ × Family) × ℕ × VSet =>
    above p.1.1 p.1.2 p.2) (encProd (encProd encUnary fEnc) keyEnc) encBool := by
  have h := ComputableInPolyTime.fst (encProd encUnary fEnc) keyEnc
  have hp := ComputableInPolyTime.snd (encProd encUnary fEnc) keyEnc
  have hl := cardFP families (linkFP h.snd' hp.fst' hp.snd')
  have he := ComputableInPolyTime.unary_sub.comp (hp.fst'.prod (cardFP vertices hp.snd'))
  have ha := (ComputableInPolyTime.unary_to_binary.comp h.fst').binary_pow' he
  exact ComputableInPolyTime.binary_lt.comp
    (ha.prod (ComputableInPolyTime.unary_to_binary.comp hl))

theorem firstMax {α : Type} (f : α → ℕ) (l : List α) :
    l.argmax f = l.find? (fun x => l.all fun y => decide (f y ≤ f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.argmax_cons]
    cases he : l.argmax f with
    | none =>
      simp [List.argmax_eq_none.mp he]
    | some c =>
      have hm : c ∈ l.argmax f := he
      have hmem := List.argmax_mem hm
      have hle : ∀ b ∈ l, f b ≤ f c := fun _ hb => List.le_of_mem_argmax hb hm
      by_cases h : f a < f c
      · rw [List.find?_cons_of_neg]
        · simp only [h,↓reduceIte]
          rw [← he,ih]
          apply List.find?_congr rfl
          intro x _
          apply Bool.eq_iff_iff.mpr
          simp
          exact fun hb => h.le.trans (hb _ hmem)
        · intro hh
          exact (not_le_of_gt h) (of_decide_eq_true (List.all_eq_true.mp hh c
            (.tail _ hmem)))
      · rw [List.find?_cons_of_pos]
        · simp [h]
        · simp
          exact fun x hx => (hle x hx).trans (le_of_not_gt h)

def pick (r A : ℕ) (F : Family) :=
  ((candidates r F).filter (above A F)).argmax (fun p => p.2.card)

theorem pick_eq {n r : ℕ} {F : Family} (A : ℕ) (hf : Bounded n r F) :
    pick r A F = worst A F := by
  rw [pick,candidates_eq hf]
  rfl

theorem pickFP (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Family => pick r p.1 p.2)
      (encProd encUnary fEnc) (Turing.MultiTapeTM.encOption keyEnc) := by
  have hl := ((candidatesFP r).comp (.snd encUnary fEnc)).filterWithInput
    (test := fun p => above p.1 p.2) aboveFP
  unfold pick
  simp_rw [firstMax]
  apply hl.findWithInput (test := fun p x =>
    ((candidates r p.2).filter (above p.1 p.2)).all fun y => decide (y.2.card ≤ x.2.card))
  apply (hl.comp (.fst _ keyEnc)).allWithInput (test := fun p y =>
    decide (y.2.card ≤ p.2.2.card))
  exact ComputableInPolyTime.unary_le.comp ((cardFP vertices
    (ComputableInPolyTime.snd _ keyEnc).snd').prod (cardFP vertices
    (ComputableInPolyTime.fst _ keyEnc).snd'.snd'))

end FP
end FeasibleLowerBounds
