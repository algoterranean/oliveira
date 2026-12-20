module
public import FeasibleLowerBounds.Presentation

/-! Classical propositional proofs over one-sorted ground terms with nine parameters. The auxiliary fail and gap terms supply Henkin witnesses for induction. They are absent from the program language. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Bootstrap
set_option linter.unusedSectionVars false
variable {R : Type} [Zero R] [Add R] [Mul R] [LE R]
open Digits
open Digits.Recursion (statement polynomial circuit)

namespace Calculus

open Filter

mutual
inductive Tree
  | input : Fin 9 → Tree
  | zero : Tree
  | succ : Tree → Tree
  | add : Tree → Tree → Tree
  | mul : Tree → Tree → Tree
  | len : Tree → Tree
  | shr : Tree → Tree → Tree
  | smash : Tree → Tree → Tree
  | app {n : ℕ} : T n → Vec Tree n → Tree
  | fail : Condition → Tree
  | gap {n : ℕ} : Bool → T (n+1) → T (n+1) → Vec Tree n → Tree

inductive Poly
  | var : Poly
  | const : Tree → Poly
  | succ : Poly → Poly
  | add : Poly → Poly → Poly
  | mul : Poly → Poly → Poly

inductive Condition
  | eq : Poly → Poly → Condition
  | le : Poly → Poly → Condition
  | disj : Condition → Condition → Condition
  | imp : Condition → Condition → Condition
end

inductive F
  | eq : Tree → Tree → F
  | le : Tree → Tree → F
  | not : F → F
  | and : F → F → F
  | or : F → F → F
  | imp : F → F → F

def Poly.atWord (x : Tree) : Poly → Tree
  | .var => x
  | .const a => a
  | .succ a => .succ (a.atWord x)
  | .add a b => .add (a.atWord x) (b.atWord x)
  | .mul a b => .mul (a.atWord x) (b.atWord x)

def Condition.atWord (x : Tree) : Condition → F
  | .eq a b => .eq (a.atWord x) (b.atWord x)
  | .le a b => .le (a.atWord x) (b.atWord x)
  | .disj p q => .or (p.atWord x) (q.atWord x)
  | .imp p q => .imp (p.atWord x) (q.atWord x)

def atom (e : Bool) (a b : T (n+1)) (v : Vec Tree n) (x : Tree) : F :=
  if e then .eq (.app a (push x v)) (.app b (push x v))
  else .le (.app a (push x v)) (.app b (push x v))

def same : {n : ℕ} → Vec Tree n → Vec Tree n → F
  | 0, _, _ => .eq .zero .zero
  | _+1, v, w => .and (.eq (v 0) (w 0)) (same (fun i => v i.succ) (fun i => w i.succ))

def holds (v : F → Prop) : F → Prop
  | .not a => ¬holds v a
  | .and a b => holds v a ∧ holds v b
  | .or a b => holds v a ∨ holds v b
  | .imp a b => holds v a → holds v b
  | p => v p

/-- An ordinary classical propositional Hilbert calculus with all tautologies. -/
inductive Derives (A : F → Prop) : F → Prop
  | given {p} : A p → Derives A p
  | taut {p} : (∀ v, holds v p) → Derives A p
  | mp {p q} : Derives A (.imp p q) → Derives A p → Derives A q

variable {A : F → Prop} {p q : F}

theorem Derives.sound (h : Derives A p) (v : F → Prop)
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

theorem limit {α : Type} (u : Ultrafilter α) (v : α → F → Prop) (p : F) :
    (∀ᶠ i in u, holds (v i) p) ↔ holds (fun a => ∀ᶠ i in u, v i a) p := by
  match p with
  | .not a =>
    simp only [holds,Ultrafilter.eventually_not,limit u v a]
  | .and a b => simp only [holds,eventually_and,limit u v a,limit u v b]
  | .or a b => simp only [holds,Ultrafilter.eventually_or,limit u v a,limit u v b]
  | .imp a b => simp only [holds,Ultrafilter.eventually_imp,limit u v a,limit u v b]
  | .eq _ _ | .le _ _ => rfl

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
  have hall (a : F) (ha : A a) : holds z a := by
    let x : {a // A a} := ⟨a,ha⟩
    apply (limit u v a).mp
    have hx : ∀ᶠ s : I in atTop, x ∈ s :=
      (eventually_ge_atTop ({x} : I)).mono fun _ hi => hi (Finset.mem_singleton_self x)
    exact (hx.filter_mono (Ultrafilter.of_le _)).mono fun s hs => (hv s).1 x hs
  have hh := (limit u v p).mpr (h z hall)
  obtain ⟨s,hs⟩ := hh.exists
  exact (hv s).2 hs


end Calculus

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
