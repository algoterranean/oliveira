module
public import FeasibleLowerBounds.JerabekBase

/-!
Read the term-naming and recursion axioms back from their universally closed first-order
sentences. The index occupies the last position of a recursive call.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

variable {M : Type} [L.Structure M]

theorem app_eval (f : Symbol n) (v : Vec (Body m) n) (ρ : Vec M m) :
    (Body.app f v).eval ρ = op f (fun i => (v i).eval ρ) := rfl

theorem vars_eval (ρ : Vec M n) : (fun i => (vars i).eval ρ) = ρ := rfl

theorem params_eval (ρ : Vec M n) (x : M) :
    (fun i => (Scheme.params i).eval (last ρ x)) = ρ := by
  funext i
  change last ρ x i.castSucc = ρ i
  simp [last]

theorem y_eval (ρ : Vec M n) (x : M) : Scheme.y.eval (last ρ x) = x := by
  change last ρ x (Fin.last n) = x
  simp [last]

theorem eval_last (ρ : Vec M n) (v : Vec (Body n) m) (x : Body n) :
    (fun i => (last v x i).eval ρ) = last (fun i => (v i).eval ρ) (x.eval ρ) :=
  map_last (Body.eval ρ) v x

variable [M ⊨ Fragment]

theorem naming (t : Body n) (ρ : Vec M n) : op (.name t) ρ = t.eval ρ :=
  instance_of (.name t) ρ

variable (g : Symbol n) (h₀ h₁ : Symbol (n+2)) (b : Symbol (n+1))
local notation "f" => Symbol.recursion g h₀ h₁ b

theorem bounded (v : Vec M (n+1)) : op f v ≤ op b v :=
  instance_of (.bound g h₀ h₁ b) v

theorem start (v : Vec M n) :
    op g v ≤ op b (last v 0) → op f (last v 0) = op g v := by
  have h := instance_of (.start g h₀ h₁ b) v
  simp only [Scheme.start,Pred.holds,app_eval,eval_last,Body.at_zero,vars_eval] at h
  exact h

theorem even (v : Vec M n) (y : M) (hy : y ≠ 0) :
    let r := op h₀ (last (last v y) (op f (last v y)))
    r ≤ op b (last v (succ (succ 0)*y)) → op f (last v (succ (succ 0)*y)) = r := by
  have h := instance_of (.even g h₀ h₁ b) (last v y)
  simp only [Scheme.even,Pred.holds,Pred.conj_iff,Pred.neg,app_eval,eval_last,vars_eval,
    params_eval,Body.at_times,Body.two,Body.one,Body.at_succ,Body.at_zero,y_eval] at h
  exact fun hl => h ⟨hy,hl⟩

theorem odd (v : Vec M n) (y : M) :
    let r := op h₁ (last (last v y) (op f (last v y)))
    let z := succ (succ (succ 0)*y)
    r ≤ op b (last v z) → op f (last v z) = r := by
  have h := instance_of (.odd g h₀ h₁ b) (last v y)
  simp only [Scheme.odd,Pred.holds,app_eval,eval_last,vars_eval,params_eval,Body.at_times,
    Body.two,Body.one,Body.at_succ,Body.at_zero,y_eval] at h
  exact h

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
