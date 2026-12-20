module
public import FeasibleLowerBounds.Target
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

/-! Feasible representations of vertex sets and families, with the same canonical order as the executable selector. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP

abbrev Wd := List Bool


def compareAt (xs ys : List ℕ) :=
  ((xs.zip ys).find? fun p => decide (p.1 ≠ p.2)).getD (xs.length,ys.length)

theorem compareAt_spec (xs ys : List ℕ) :
    (compareAt xs ys).1 ≤ (compareAt xs ys).2 ↔ xs ≤ ys := by
  induction xs generalizing ys with
  | nil =>
    simp [compareAt]
    cases ys with
    | nil => exact le_refl _
    | cons => exact le_of_lt (show List.Lex (· < ·) [] _ from .nil)
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hn : ¬ x :: xs ≤ [] := not_le_of_gt (show [] < x :: xs from List.Lex.nil)
      simp [compareAt,hn]
    | cons y ys =>
      have heq : x :: xs ≤ y :: ys ↔ x < y ∨ x = y ∧ xs ≤ ys := by
        constructor
        · intro h
          rcases lt_or_eq_of_le h with hh|hh
          · change List.Lex (· < ·) (x :: xs) (y :: ys) at hh
            cases hh with
            | rel h => exact Or.inl h
            | cons h => exact Or.inr ⟨rfl,le_of_lt h⟩
          · obtain ⟨rfl,rfl⟩ := List.cons.inj hh
            exact Or.inr ⟨rfl,le_refl _⟩
        · rintro (hl|⟨rfl,h⟩)
          · exact le_of_lt (show x :: xs < y :: ys from List.Lex.rel hl)
          · exact List.cons_le_cons _ h
      rw [heq]
      specialize ih ys
      by_cases h : x = y
      · subst y
        simp only [compareAt,List.zip_cons_cons,List.find?_cons] at ih ⊢
        cases he : (xs.zip ys).find? (fun p => decide (p.1 ≠ p.2)) <;>
          rw [he] at ih <;> simpa using ih
      · simp [compareAt,h]
        omega

theorem listLE : ComputableInPolyTime (fun p : List ℕ × List ℕ => decide (p.1 ≤ p.2))
    (encProd (encList encUnary) (encList encUnary)) encBool := by
  have hz := ComputableInPolyTime.zip encUnary encUnary
  have hl := ComputableInPolyTime.length (encL := encList encUnary) encUnary
  have hf := hz.findWithInput (test := fun _ p => decide (p.1 ≠ p.2)) (by polytime)
  have hg := hf.optionGetDWithInput
    ((hl.comp (.fst _ _)).prod (hl.comp (.snd _ _)))
  have hh : ComputableInPolyTime (fun p : List ℕ × List ℕ => compareAt p.1 p.2)
      (encProd (encList encUnary) (encList encUnary)) (encProd encUnary encUnary) := hg
  simp_rw [← compareAt_spec]
  exact ComputableInPolyTime.unary_le.comp hh

structure Sorter (α : Type) where
  enc : α ↪ Wd
  rel : α → α → Prop
  dec : DecidableRel rel
  trans : IsTrans α rel
  asym : Std.Antisymm rel
  total : Std.Total rel
  fp : letI := dec
       ComputableInPolyTime (fun p : α × α => decide (rel p.1 p.2))
          (encProd enc enc) encBool

attribute [instance] Sorter.dec Sorter.trans Sorter.asym Sorter.total

variable {α γ : Type} {enc : γ ↪ Wd}

def Sorter.lst (d : Sorter α) (s : Finset α) := s.sort d.rel

def Sorter.set (d : Sorter α) : Finset α ↪ Wd :=
  ⟨fun s => encList d.enc (d.lst s),by
    intro s t h
    have he := (encList d.enc).injective h
    classical
    simpa only [Sorter.lst,sort_toFinset] using congrArg List.toFinset he⟩

variable (d : Sorter α)

theorem listOf (d : Sorter α) : ComputableInPolyTime d.lst d.set (encList d.enc) :=
  .of_eq fun _ => rfl

theorem setOf [DecidableEq α] (d : Sorter α) :
    ComputableInPolyTime List.toFinset (encList d.enc) d.set := by
  have h₁ := ComputableInPolyTime.dedup
    (ComputableInPolyTime.id' (encIn := encList d.enc))
  have h₂ := ComputableInPolyTime.mergeSortWithInput (r := fun _ => d.rel) h₁
    (d.fp.comp (g := fun p : (List α × α) × α => (p.1.2,p.2)) (by polytime))
    (fun _ _ _ _ => d.trans.trans _ _ _) (fun _ => d.total.total)
  apply h₂.of_enc_eq
  intro l
  change encList d.enc (l.toFinset.sort d.rel) = _
  have he : l.toFinset = ⟨l.dedup, l.nodup_dedup⟩ :=
    (List.toFinset_dedup (l := l)).symm.trans (List.toFinset_eq l.nodup_dedup).symm
  rw [he,Finset.sort,Multiset.coe_sort]

def vertices : Sorter ℕ where
  enc := encUnary
  rel := (· ≤ ·)
  dec := inferInstance
  trans := inferInstance
  asym := inferInstance
  total := inferInstance
  fp := ComputableInPolyTime.unary_le

abbrev vEnc := vertices.set

def families : Sorter VSet where
  enc := vEnc
  rel := precedes
  dec := inferInstance
  trans := inferInstance
  asym := inferInstance
  total := inferInstance
  fp := listLE.comp ((listOf vertices |>.comp (.fst _ _)).prod
    (listOf vertices |>.comp (.snd _ _)))

abbrev fEnc := families.set

variable {s t : γ → Finset α} {a : γ → α}

theorem cardFP (hs : ComputableInPolyTime s enc d.set) :
    ComputableInPolyTime (fun p => (s p).card) enc encUnary := by
  simpa only [Function.comp_def,Sorter.lst,length_sort] using ((listOf d).comp hs).length_list'

variable [DecidableEq α]

theorem memFP (ha : ComputableInPolyTime a enc d.enc) (hs : ComputableInPolyTime s enc d.set) :
    ComputableInPolyTime (fun p => decide (a p ∈ s p)) enc encBool := by
  have h := ((listOf d).comp hs).anyWithInput (test := fun p x => a p == x)
    ((ha.comp (.fst _ _)).beq (.snd _ _))
  apply h.of_enc_eq
  intro p
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [Sorter.lst]

theorem unionFP (hs : ComputableInPolyTime s enc d.set)
    (ht : ComputableInPolyTime t enc d.set) :
    ComputableInPolyTime (fun p => s p ∪ t p) enc d.set := by
  have h := (setOf d).comp ((ComputableInPolyTime.listAppend d.enc).comp
    (((listOf d).comp hs).prod ((listOf d).comp ht)))
  simpa only [Function.comp_def,List.toFinset_append,Sorter.lst,sort_toFinset] using h

theorem insertFP (ha : ComputableInPolyTime a enc d.enc)
    (hs : ComputableInPolyTime s enc d.set) :
    ComputableInPolyTime (fun p => insert (a p) (s p)) enc d.set := by
  simpa only [Function.comp_def,List.toFinset_cons,Sorter.lst,sort_toFinset] using
    (setOf d).comp ((ComputableInPolyTime.cons d.enc).comp (ha.prod ((listOf d).comp hs)))

theorem filterFP (hs : ComputableInPolyTime s enc d.set)
    (test : γ → α → Prop) [∀ x, DecidablePred (test x)]
    (h : ComputableInPolyTime (fun p : γ × α => decide (test p.1 p.2))
      (encProd enc d.enc) encBool) :
    ComputableInPolyTime (fun p => (s p).filter (test p)) enc d.set := by
  have hf := (setOf d).comp (((listOf d).comp hs).filterWithInput
    (test := fun p x => decide (test p x)) h)
  apply hf.of_enc_eq
  intro p
  congr 1
  ext
  simp [Sorter.lst]

theorem sdiffFP (hs : ComputableInPolyTime s enc d.set)
    (ht : ComputableInPolyTime t enc d.set) :
    ComputableInPolyTime (fun p => s p \ t p) enc d.set := by
  have h := memFP d (.snd enc d.enc) (ht.comp (.fst _ _))
  have hf := filterFP d hs (fun p x => x ∉ t p) (by simp only [decide_not]; polytime)
  apply hf.of_enc_eq
  intro p
  congr 1
  ext
  simp

theorem subsetFP (hs : ComputableInPolyTime s enc d.set)
    (ht : ComputableInPolyTime t enc d.set) :
    ComputableInPolyTime (fun p => decide (s p ⊆ t p)) enc encBool := by
  have h := ((listOf d).comp hs).allWithInput (test := fun p x => decide (x ∈ t p))
    (memFP d (.snd _ _) (ht.comp (.fst _ _)))
  apply h.of_enc_eq
  intro p
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [Sorter.lst,Finset.subset_iff]

theorem disjointFP (hs : ComputableInPolyTime s enc d.set)
    (ht : ComputableInPolyTime t enc d.set) :
    ComputableInPolyTime (fun p => decide (Disjoint (s p) (t p))) enc encBool := by
  have hm := memFP d (.snd enc d.enc) (ht.comp (.fst _ _))
  have h := ((listOf d).comp hs).allWithInput (test := fun p x => !decide (x ∈ t p))
    (by polytime)
  apply h.of_enc_eq
  intro p
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [Sorter.lst,Finset.disjoint_left]

end FP
end FeasibleLowerBounds
