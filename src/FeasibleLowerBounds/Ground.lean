module
public import FeasibleLowerBounds.Literal
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Lattice.Union

/-! Finite propositional proofs from ground instances. Free variables act as parameters. Only atoms receive arbitrary truth values. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Ground
open Filter
abbrev F := OpenFormula
abbrev N := LFPNumTerm
abbrev S := LFPStrTerm

def holds (v : F Γ → Prop) : F Γ → Prop
  | .not a => ¬holds v a
  | .and a b => holds v a ∧ holds v b
  | .or a b => holds v a ∨ holds v b
  | .imp a b => holds v a → holds v b
  | p => v p

/-- An ordinary classical propositional Hilbert calculus with all tautologies. -/
inductive Derives (A : F Γ → Prop) : F Γ → Prop
  | given {p} : A p → Derives A p
  | taut {p} : (∀ v, holds v p) → Derives A p
  | mp {p q} : Derives A (.imp p q) → Derives A p → Derives A q

variable {A : F Γ → Prop} {p q : F Γ}

theorem Derives.sound (h : Derives A p) (v : F Γ → Prop)
    (ha : ∀ a, A a → holds v a) : holds v p := by
  induction h with
  | given h => exact ha _ h
  | taut h => exact h v
  | mp _ _ ih hk => exact ih hk

theorem finite (l : List {a // A a})
    (h : ∀ v, (∀ a ∈ l, holds v a.val) → holds v p) : Derives A p := by
  induction l generalizing p with
  | nil => exact .taut fun v => h v (by simp)
  | cons a l ih =>
    refine .mp (ih (p := .imp a.val p) ?_) (.given a.property)
    intro v hl ha
    apply h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ha
    exact hl _ hi

theorem limit {α : Type} (u : Ultrafilter α) (v : α → F Γ → Prop) (p : F Γ) :
    (∀ᶠ i in u, holds (v i) p) ↔ holds (fun a => ∀ᶠ i in u, v i a) p := by
  match p with
  | .not a =>
    simp only [holds,Ultrafilter.eventually_not,limit u v a]
  | .and a b => simp only [holds,eventually_and,limit u v a,limit u v b]
  | .or a b => simp only [holds,Ultrafilter.eventually_or,limit u v a,limit u v b]
  | .imp a b => simp only [holds,Ultrafilter.eventually_imp,limit u v a,limit u v b]
  | .eqNum _ _ | .eqStr _ _ | .leNum _ _ | .bit _ _ => rfl

theorem compact (h : ∀ v, (∀ a, A a → holds v a) → holds v p) : Derives A p := by
  classical
  by_contra hn
  let I := Finset {a // A a}
  have hex (s : I) : ∃ v, (∀ a ∈ s, holds v a.val) ∧ ¬holds v p := by
    by_contra! ht
    apply hn
    apply finite s.toList
    exact fun v hv => ht v (fun a ha => hv a (Finset.mem_toList.mpr ha))
  choose v hv using hex
  let u := Ultrafilter.of (atTop : Filter I)
  let z := fun a => ∀ᶠ i in u, v i a
  have hall (a : F Γ) (ha : A a) : holds z a := by
    let x : {a // A a} := ⟨a,ha⟩
    apply (limit u v a).mp
    have hx : ∀ᶠ s : I in atTop, x ∈ s :=
      (eventually_ge_atTop ({x} : I)).mono fun _ hi => hi (Finset.mem_singleton_self x)
    exact (hx.filter_mono (Ultrafilter.of_le _)).mono fun s hs => (hv s).1 x hs
  have hh := (limit u v p).mpr (h z hall)
  obtain ⟨s,hs⟩ := hh.exists
  exact (hv s).2 hs

end Ground

end Internal
end FeasibleLowerBounds
