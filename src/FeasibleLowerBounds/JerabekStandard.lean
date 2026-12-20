module
public import FeasibleLowerBounds.JerabekNat

/-!
Verify every sentence of the target theory on ordinary binary naturals. This also supplies a
nonvacuity check on the translation.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

namespace Standard

theorem axiom_valid {p : L.Sentence} (h : Axiom Pred.Sharp Pred.QF p) : ℕ ⊨ p := by
  cases h with
  | az =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.az (v 0))
  | add =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.asucc (v 0) (v 1))
  | mz =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.mz (v 0))
  | mul =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.msucc (v 0) (v 1))
  | oz =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.oz (v 0))
  | order =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.osucc (v 1) (v 0))
  | first =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.first (v 0))
  | bit =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.digit (v 0) (v 1))
  | empty =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.empty)
  | more =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.more (x := v 0))
  | unit =>
    rw [close_iff]
    intro v
    basic_instance (Ordinary.model.unit)
  | smash =>
    rw [close_iff]
    intro v
    simp only [Pred.holds,Pred.neg,Pred.conj_iff,Body.half,Body.one,Body.two,Body.at_smash,
      Body.at_shift,Body.at_succ,Body.at_zero,Body.at_times]
    intro hx
    exact ⟨Ordinary.model.double (x := v 0) hx,Ordinary.model.product (v 1) (y := v 0) hx⟩
  | name a =>
    rw [close_iff]
    exact name a
  | bound g h k t =>
    rw [close_iff]
    exact bound g h k t
  | start g h k t =>
    rw [close_iff]
    intro v
    simp only [Scheme.start,Pred.holds,app_eval,eval_last,Body.at_zero,vars_eval]
    exact initial g h k t v
  | even g h k t =>
    rw [close_iff]
    intro w
    obtain ⟨v,y,rfl⟩ := split w
    simp only [Scheme.even,Pred.holds,Pred.conj_iff,Pred.neg,app_eval,eval_last,vars_eval,
      params_eval,Body.at_times,Body.two,Body.one,Body.at_succ,Body.at_zero,y_eval]
    exact fun a => even g h k t v y a.1 a.2
  | odd g h k t =>
    rw [close_iff]
    intro w
    obtain ⟨v,y,rfl⟩ := split w
    simp only [Scheme.odd,Pred.holds,app_eval,eval_last,vars_eval,params_eval,Body.at_times,
      Body.two,Body.one,Body.at_succ,Body.at_zero,y_eval]
    exact odd g h k t v y
  | ind hp =>
    rw [induction_iff]
    intro v hb hs x
    induction x with
    | zero => exact hb
    | succ x ih =>
      have h := hs x ih
      rw [Body.at_succ] at h
      exact h
  | pind hp =>
    rw [induction_iff]
    intro v hb hs x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases hz : x = 0
      · subst x; exact hb
      apply hs x
      rw [Body.half,Body.at_shift,Body.one,Body.at_succ,Body.at_zero]
      exact ih (x/2) (by omega)

scoped instance model : ℕ ⊨ PV₁ :=
  PV₁.model_iff.mpr fun _ h => axiom_valid h

/-- The two interpreters agree on *all* source programs at ordinary inputs.
In particular the agreement covers guards that fail. -/
theorem run_eq {n : ℕ} (a : T n) (v : Vec ℕ n) : run a v = Ordinary.run a v := by
  match n, a, v with
  | _, .arg _, _ | _, .zero, _ | _, .one, _ => rfl
  | _, .add a b, v => exact congrArg₂ Nat.add (run_eq a v) (run_eq b v)
  | _, .mul a b, v => exact congrArg₂ Nat.mul (run_eq a v) (run_eq b v)
  | _, .len a, v => exact congrArg Nat.size (run_eq a v)
  | _, .shr a b, v => exact congrArg₂ Ordinary.shift (run_eq a v) (run_eq b v)
  | _, .smash a b, v => exact congrArg₂ Ordinary.smash (run_eq a v) (run_eq b v)
  | _, .comp a σ, v =>
    rw [comp,Ordinary.run,run_eq a,funext fun i => run_eq (σ i) v]
  | _, @Digits.Recursion.Term.limited m g h k b, v =>
    let w := fun i : Fin m => v i.succ
    have e : v = push (v 0) w := by
      funext i
      cases i using Fin.cases <;> simp [w,push]
    rw [e,loop_call,application,Ordinary.applied]
    simp only [naming,stepSymbol_eval,boundSymbol_eval]
    change Ordinary.fold (run g w)
      (fun x z => run h (push x (push z w)))
      (fun x z => run k (push x (push z w)))
      (fun x => run b (push x w)) (v 0) = _
    rw [run_eq g,funext (fun x => funext fun z => run_eq h (push x (push z w))),
      funext (fun x => funext fun z => run_eq k (push x (push z w))),
      funext fun x => run_eq b (push x w)]

end Standard

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
