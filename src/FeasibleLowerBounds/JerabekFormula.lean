module
public import FeasibleLowerBounds.JerabekLanguage

/-!
The two grammars of induction predicates. Ordinary induction permits only basic arithmetic
with sharply bounded quantifiers. Polynomial induction permits open formulas over the extended
language.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

variable {M : Type} [L.Structure M]

def val (ρ : Args M n) (t : X n) := t.realize (Sum.elim Empty.elim ρ)
def realizes (ρ : Args M n) (p : Y n) := p.Realize Empty.elim ρ
def lift (t : X n) : X (n+1) := t.relabel (Sum.map id Fin.castSucc)
def newVar : X (n+1) := free (Fin.last n)

theorem val_lift (ρ : Args M n) (x : M) (t : X n) :
    val (last ρ x) (lift t) = val ρ t := by
  rw [val,lift,Term.realize_relabel,val]
  apply congrArg (fun f => t.realize f)
  funext i
  cases i with
  | inl e => exact e.elim
  | inr i => exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => M) x ρ i

theorem val_new (ρ : Args M n) (x : M) : val (last ρ x) newVar = x :=
  Fin.snoc_last (α := fun _ : Fin (n+1) => M) x ρ

def lifted (v : Args (X m) n) : Args (X (m+1)) (n+1) := prepend newVar (fun i => lift (v i))

theorem val_lifted (v : Args (X m) n) (ρ : Args M m) (x : M) :
    (fun i => val (last ρ x) (lifted v i)) = prepend x (fun i => val ρ (v i)) := by
  funext i
  cases i using Fin.cases with
  | zero => exact val_new ρ x
  | succ i => simpa only [lifted,prepend,Fin.cons_succ] using val_lift ρ x (v i)

def leF (a b : X n) : Y n := .rel Relation.le ![a,b]
def LEval (a b : M) : Prop := RelMap (L := L) Relation.le ![a,b]

theorem leF_iff (ρ : Args M n) (a b : X n) :
    realizes ρ (leF a b) ↔ LEval (val ρ a) (val ρ b) := by
  apply iff_of_eq
  change RelMap (L := L) Relation.le (fun i => val ρ (![a,b] i)) = _
  apply congrArg (RelMap (L := L) Relation.le)
  funext i
  fin_cases i <;> rfl

/-- Negation and the existential quantifier can be expressed with implication,
falsity and universal quantification. The newly bound variable occupies slot zero. -/
inductive Pred : ℕ → Type where
  | bot {n : ℕ} : Pred n
  | eq {n : ℕ} : Body n → Body n → Pred n
  | le {n : ℕ} : Body n → Body n → Pred n
  | imp {n : ℕ} : Pred n → Pred n → Pred n
  | ball {n : ℕ} : Body n → Pred (n+1) → Pred n

namespace Pred

def neg (p : Pred n) := p.imp .bot
def conj (p q : Pred n) := (p.imp q.neg).neg
def disj (p q : Pred n) := p.neg.imp q
def equiv (p q : Pred n) := (p.imp q).conj (q.imp p)
def lt (a b : Body n) := (le a b).conj (eq a b).neg

inductive QF : {n : ℕ} → Pred n → Prop where
  | bot {n : ℕ} : QF (bot (n := n))
  | eq {n : ℕ} (a b : Body n) : QF (.eq a b)
  | le {n : ℕ} (a b : Body n) : QF (.le a b)
  | imp {n : ℕ} {p q : Pred n} : QF p → QF q → QF (p.imp q)

inductive Sharp : {n : ℕ} → Pred n → Prop where
  | bot {n : ℕ} : Sharp (bot (n := n))
  | eq {n : ℕ} {a b : Body n} : a.Arithmetic → b.Arithmetic → Sharp (.eq a b)
  | le {n : ℕ} {a b : Body n} : a.Arithmetic → b.Arithmetic → Sharp (.le a b)
  | imp {n : ℕ} {p q : Pred n} : Sharp p → Sharp q → Sharp (p.imp q)
  | ball {n : ℕ} {t : Body n} {p : Pred (n+1)} : t.Arithmetic → Sharp p → Sharp (.ball t p)

def render : {n m : ℕ} → Args (X m) n → Pred n → Y m
  | _, _, _, .bot => .falsum
  | _, _, v, .eq a b => .equal (a.render v) (b.render v)
  | _, _, v, .le a b => leF (a.render v) (b.render v)
  | _, _, v, .imp p q => .imp (render v p) (render v q)
  | _, _, v, .ball t p => .all (.imp (leF newVar (lift (t.length.render v))) (render (lifted v) p))

def holds : {n : ℕ} → Args M n → Pred n → Prop
  | _, _, .bot => False
  | _, ρ, .eq a b => a.eval ρ = b.eval ρ
  | _, ρ, .le a b => LEval (a.eval ρ) (b.eval ρ)
  | _, ρ, .imp p q => holds ρ p → holds ρ q
  | _, ρ, .ball t p => ∀ x, LEval x (t.length.eval ρ) → holds (prepend x ρ) p

theorem eval_body (v : Args (X m) n) (ρ : Args M m) (t : Body n) :
    val ρ (t.render v) = t.eval (fun i => val ρ (v i)) := Body.render_eval v ρ t

theorem truth {n m : ℕ} (v : Args (X m) n) (ρ : Args M m) (p : Pred n) :
    realizes ρ (p.render v) ↔ p.holds (fun i => val ρ (v i)) := by
  match p with
  | .bot => rfl
  | .eq a b =>
    change val ρ (a.render v) = val ρ (b.render v) ↔ _
    rw [eval_body,eval_body]
    rfl
  | .le a b => rw [render,leF_iff,eval_body,eval_body]; rfl
  | .imp p q => exact imp_congr (truth v ρ p) (truth v ρ q)
  | .ball t p =>
    rw [render,realizes,BoundedFormula.realize_all,holds]
    refine forall_congr' fun x => ?_
    change (realizes (last ρ x) (leF newVar (lift (t.length.render v))) →
      realizes (last ρ x) (p.render (lifted v))) ↔ _
    rw [leF_iff,val_lift,val_new,eval_body,truth (lifted v) (last ρ x) p,val_lifted]

theorem conj_iff (p q : Pred n) (ρ : Args M n) : (p.conj q).holds ρ ↔ p.holds ρ ∧ q.holds ρ := by
  simp only [conj,neg,holds]
  tauto

theorem disj_iff (p q : Pred n) (ρ : Args M n) : (p.disj q).holds ρ ↔ p.holds ρ ∨ q.holds ρ := by
  simp only [disj,neg,holds]
  tauto

theorem equiv_iff (p q : Pred n) (ρ : Args M n) : (p.equiv q).holds ρ ↔ (p.holds ρ ↔ q.holds ρ) :=
  (conj_iff _ _ ρ).trans ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

end Pred

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
