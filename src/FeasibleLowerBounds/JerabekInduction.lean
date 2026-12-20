module
public import FeasibleLowerBounds.JerabekFormula

/-!
The induction axioms as closed Mathlib first-order sentences. The schema is parameterized by
the two arguments of the step, with the exact IND and PIND pairs fixed in the theory.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

variable {M : Type} [L.Structure M]

def op (f : Symbol n) (v : Args M n) := funMap (L := L) f v
def zero (M : Type) [L.Structure M] : M := op (.base .zero) Fin.elim0
def succ (x : M) : M := op (.base .succ) ![x]
def plus (x y : M) : M := op (.base .plus) ![x,y]
def times (x y : M) : M := op (.base .times) ![x,y]
def length (x : M) : M := op (.base .length) ![x]
def shift (x i : M) : M := op (.base .shift) ![x,i]
def smash (x y : M) : M := op (.base .smash) ![x,y]

theorem map0 {α β : Type} (f : α → β) : (fun i : Fin 0 => f (Fin.elim0 i)) = Fin.elim0 :=
  Subsingleton.elim _ _

theorem map1 {α β : Type} (f : α → β) (a : α) :
    (fun i => f (![a] i)) = ![f a] := by funext i; fin_cases i; rfl

theorem map2 {α β : Type} (f : α → β) (a b : α) :
    (fun i => f (![a,b] i)) = ![f a,f b] := by funext i; fin_cases i <;> rfl

namespace Body
theorem at_zero (ρ : Args M n) : Body.zero.eval ρ = Jerabek.zero M := by
  rw [Body.zero,eval,map0]
  rfl
theorem at_succ (ρ : Args M n) (a : Body n) :
    (Body.succ a).eval ρ = Jerabek.succ (a.eval ρ) := by
  rw [Body.succ,eval,map1]
  rfl
theorem at_plus (ρ : Args M n) (a b : Body n) :
    (Body.plus a b).eval ρ = Jerabek.plus (a.eval ρ) (b.eval ρ) := by
  rw [Body.plus,eval,map2]
  rfl
theorem at_times (ρ : Args M n) (a b : Body n) :
    (Body.times a b).eval ρ = Jerabek.times (a.eval ρ) (b.eval ρ) := by
  rw [Body.times,eval,map2]
  rfl
theorem at_length (ρ : Args M n) (a : Body n) :
    (Body.length a).eval ρ = Jerabek.length (a.eval ρ) := by
  rw [Body.length,eval,map1]
  rfl
theorem at_shift (ρ : Args M n) (a b : Body n) :
    (Body.shift a b).eval ρ = Jerabek.shift (a.eval ρ) (b.eval ρ) := by
  rw [Body.shift,eval,map2]
  rfl
theorem at_smash (ρ : Args M n) (a b : Body n) :
    (Body.smash a b).eval ρ = Jerabek.smash (a.eval ρ) (b.eval ρ) := by
  rw [Body.smash,eval,map2]
  rfl
end Body

def close (p : Pred n) : L.Sentence := (p.render free).alls

theorem close_iff (M : Type) [L.Structure M] (p : Pred n) :
    M ⊨ close p ↔ ∀ ρ : Args M n, p.holds ρ := by
  simp only [close,Sentence.Realize,BoundedFormula.realize_alls,
    show (default : Empty → M) = Empty.elim from Subsingleton.elim _ _]
  exact forall_congr' fun ρ => Pred.truth free ρ p

def atValue (p : Pred (n+1)) (a : Body (n+1)) : Y (n+1) :=
  p.render (prepend (a.render (lifted free)) (fun i : Fin n => lift (free i)))

def induction (p : Pred (n+1)) (a b : Body (n+1)) : L.Sentence :=
  let init := p.render (prepend (Body.zero.render free) (free (n := n)))
  let step : Y n := .all (.imp (atValue p a) (atValue p b))
  let finish : Y n := .all (p.render (lifted free))
  (BoundedFormula.imp init (.imp step finish)).alls

theorem atValue_iff (p : Pred (n+1)) (a : Body (n+1)) (ρ : Args M n) (x : M) :
    realizes (last ρ x) (atValue p a) ↔ p.holds (prepend (a.eval (prepend x ρ)) ρ) := by
  rw [atValue,Pred.truth,map_push,Pred.eval_body,val_lifted]
  have he : (fun i : Fin n => val (last ρ x) (lift (free i))) = ρ :=
    funext fun _ => val_lift _ _ _
  rw [he]
  rfl

theorem induction_iff (M : Type) [L.Structure M] (p : Pred (n+1)) (a b : Body (n+1)) :
    M ⊨ induction p a b ↔ ∀ ρ : Args M n, p.holds (prepend (zero M) ρ) →
      (∀ x, p.holds (prepend (a.eval (prepend x ρ)) ρ) → p.holds (prepend (b.eval (prepend x ρ)) ρ)) →
      ∀ x, p.holds (prepend x ρ) := by
  simp only [induction,Sentence.Realize,BoundedFormula.realize_alls,
    show (default : Empty → M) = Empty.elim from Subsingleton.elim _ _,
    BoundedFormula.realize_imp,BoundedFormula.realize_all]
  refine forall_congr' fun ρ => imp_congr ?_ (imp_congr (forall_congr' fun x =>
    imp_congr (atValue_iff p a ρ x) (atValue_iff p b ρ x)) (forall_congr' fun x => ?_))
  · change realizes ρ (p.render (prepend (Body.zero.render free) free)) ↔ _
    rw [Pred.truth,map_push,Pred.eval_body,Body.at_zero]
    rfl
  · change realizes (last ρ x) (p.render (lifted free)) ↔ _
    rw [Pred.truth,val_lifted]
    rfl

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
