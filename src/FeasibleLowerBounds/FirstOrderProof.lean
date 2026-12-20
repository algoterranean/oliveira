module
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Lattice.Union

/-!
Finitary classical first-order reasoning with equality and Henkin witnesses. This calculus is
uniform in a Mathlib first-order signature and a set of sentences. No arithmetic symbols or
induction rules are built into the logic.
-/

@[expose] public section

namespace FeasibleLowerBounds.FirstOrderProof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
variable {n k : ℕ}

variable (Λ : Language.{0,0})
abbrev Form (n : ℕ) := Λ.BoundedFormula Empty n

/-- The last constructor names a possible counterexample to a universal
formula with the indicated parameters. These names never occur in Λ. -/
inductive Ground
  | seed
  | app {n : ℕ} : Λ.Functions n → (Fin n → Ground) → Ground
  | witness {n : ℕ} : Form Λ (n+1) → (Fin n → Ground) → Ground

abbrev Env (n : ℕ) := Fin n → Ground Λ

inductive Atom
  | eq : Ground Λ → Ground Λ → Atom
  | rel {n : ℕ} : Λ.Relations n → Env Λ n → Atom
  | all {n : ℕ} : Form Λ (n+1) → Env Λ n → Atom

inductive Formula
  | bot
  | atom : Atom Λ → Formula
  | and : Formula → Formula → Formula
  | imp : Formula → Formula → Formula

variable {Λ}

def substitute (v : Env Λ n) : Λ.Term (Empty ⊕ Fin n) → Ground Λ
  | .var (.inl e) => e.elim
  | .var (.inr i) => v i
  | .func f ts => .app f (fun i => substitute v (ts i))

def instantiate (v : Env Λ n) : Form Λ n → Formula Λ
  | .falsum => .bot
  | .equal a b => .atom (.eq (substitute v a) (substitute v b))
  | .rel r ts => .atom (.rel r (fun i => substitute v (ts i)))
  | .imp p q => .imp (instantiate v p) (instantiate v q)
  | .all p => .atom (.all p v)

def sentence (p : Λ.Sentence) : Formula Λ := instantiate Fin.elim0 p
def same : {n : ℕ} → Env Λ n → Env Λ n → Formula Λ
  | 0, _, _ => .imp .bot .bot
  | _+1, v, w => .and (.atom (.eq (v 0) (w 0))) (same (fun i => v i.succ) (fun i => w i.succ))

def extend (v : Env Λ n) (a : Ground Λ) : Env Λ (n+1) := Fin.snoc v a

def holds (v : Atom Λ → Prop) : Formula Λ → Prop
  | .bot => False
  | .atom a => v a
  | .and p q => holds v p ∧ holds v q
  | .imp p q => holds v p → holds v q

local infix:50 " ≡₀ " => fun a b => Formula.atom (Atom.eq a b)
local infixr:25 " ⇒₀ " => Formula.imp

inductive Rule (T : Λ.Theory) : Formula Λ → Prop
  | theory {p : Λ.Sentence} : p ∈ T → Rule T (sentence p)
  | refl (x : Ground Λ) : Rule T (x ≡₀ x)
  | symm (x y : Ground Λ) : Rule T (x ≡₀ y ⇒₀ y ≡₀ x)
  | trans (x y z : Ground Λ) : Rule T (x ≡₀ y ⇒₀ y ≡₀ z ⇒₀ x ≡₀ z)
  | func {n : ℕ} (f : Λ.Functions n) (v w : Env Λ n) :
      Rule T (same v w ⇒₀ Ground.app f v ≡₀ Ground.app f w)
  | rel {n : ℕ} (r : Λ.Relations n) (v w : Env Λ n) :
      Rule T (same v w ⇒₀ Formula.atom (.rel r v) ⇒₀ Formula.atom (.rel r w))
  | elim {n : ℕ} (p : Form Λ (n+1)) (v : Env Λ n) (a : Ground Λ) :
      Rule T (Formula.atom (.all p v) ⇒₀ instantiate (extend v a) p)
  | witness {n : ℕ} (p : Form Λ (n+1)) (v : Env Λ n) :
      Rule T (instantiate (extend v (.witness p v)) p ⇒₀ Formula.atom (.all p v))

/-- An inductive derivation has finitely many axiom leaves and uses
only propositional tautologies and modus ponens between leaves. -/
inductive Derives (T : Λ.Theory) : Formula Λ → Prop
  | given {p} : Rule T p → Derives T p
  | taut {p} : (∀ v, holds v p) → Derives T p
  | mp {p q} : Derives T (p ⇒₀ q) → Derives T p → Derives T q

def Proves (T : Λ.Theory) (p : Λ.Sentence) := Derives T (sentence p)

variable {T : Λ.Theory} {p q : Formula Λ}

theorem Derives.sound (h : Derives T p) (v : Atom Λ → Prop)
    (ha : ∀ a, Rule T a → holds v a) : holds v p := by
  induction h with
  | given h => exact ha _ h
  | taut h => exact h v
  | mp _ _ ih hk => exact ih hk

/-- Only a theory leaf needs to be changed when moving to a larger theory. -/
theorem Rule.mono {S : Λ.Theory} (h : Rule T p) (hs : T ⊆ S) : Rule S p := by
  cases h with
  | theory hp => exact .theory (hs hp)
  | _ => constructor

theorem Derives.mono {S : Λ.Theory} (h : Derives T p) (hs : T ⊆ S) : Derives S p := by
  induction h with
  | given h => exact .given (h.mono hs)
  | taut h => exact .taut h
  | mp _ _ ih ik => exact .mp ih ik

/-- Isolate the finitely many nonlogical sentences by induction on a proof. -/
theorem Derives.support (d : Derives T p) :
    ∃ S : Finset Λ.Sentence, (S : Λ.Theory) ⊆ T ∧ Derives (S : Λ.Theory) p := by
  classical
  induction d with
  | given h =>
    cases h with
    | theory hp =>
      exact ⟨{_}, by simpa using hp, .given (.theory (by simp))⟩
    | _ => exact ⟨∅,by simp, .given (by constructor)⟩
  | taut h => exact ⟨∅, by simp, .taut h⟩
  | mp _ _ ih ik =>
    obtain ⟨s,hs,ds⟩ := ih
    obtain ⟨r,hr,dr⟩ := ik
    refine ⟨s ∪ r,?_,.mp (ds.mono ?_) (dr.mono ?_)⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hs hr
    · rw [Finset.coe_union]
      exact Set.subset_union_left
    · rw [Finset.coe_union]
      exact Set.subset_union_right

theorem Proves.mono {S : Λ.Theory} {φ : Λ.Sentence} (d : Proves T φ) (hs : T ⊆ S) :
    Proves S φ := Derives.mono d hs

theorem Proves.support {φ : Λ.Sentence} (d : Proves T φ) :
    ∃ S : Finset Λ.Sentence, (S : Λ.Theory) ⊆ T ∧ Proves (S : Λ.Theory) φ :=
  Derives.support d

theorem finite (l : List {a // Rule T a})
    (h : ∀ v, (∀ a ∈ l, holds v a.val) → holds v p) : Derives T p := by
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

theorem limit {α : Type} (u : Ultrafilter α) (v : α → Atom Λ → Prop) (p : Formula Λ) :
    (∀ᶠ i in u, holds (v i) p) ↔ holds (fun a => ∀ᶠ i in u, v i a) p := by
  match p with
  | .bot => simp [holds]; exact Filter.NeBot.ne inferInstance
  | .atom _ => rfl
  | .and a b => simp only [holds,eventually_and,limit u v a,limit u v b]
  | .imp a b => simp only [holds,Ultrafilter.eventually_imp,limit u v a,limit u v b]

theorem compact (h : ∀ v, (∀ a, Rule T a → holds v a) → holds v p) : Derives T p := by
  classical
  by_contra hn
  let I := Finset {a // Rule T a}
  have hex (s : I) : ∃ v, (∀ a ∈ s, holds v a.val) ∧ ¬holds v p := by
    by_contra! ht
    apply hn
    apply finite s.toList
    exact fun v hv => ht v (fun a ha => hv a (Finset.mem_toList.mpr ha))
  choose v hv using hex
  let u := Ultrafilter.of (atTop : Filter I)
  let z := fun a => ∀ᶠ i in u, v i a
  have hall (a : Formula Λ) (ha : Rule T a) : holds z a := by
    let x : {a // Rule T a} := ⟨a,ha⟩
    apply (limit u v a).mp
    have hx : ∀ᶠ s : I in atTop, x ∈ s :=
      (eventually_ge_atTop ({x} : I)).mono fun _ hi => hi (Finset.mem_singleton_self x)
    exact (hx.filter_mono (Ultrafilter.of_le _)).mono fun s hs => (hv s).1 x hs
  have hh := (limit u v p).mpr (h z hall)
  obtain ⟨s,hs⟩ := hh.exists
  exact (hv s).2 hs

end FeasibleLowerBounds.FirstOrderProof
