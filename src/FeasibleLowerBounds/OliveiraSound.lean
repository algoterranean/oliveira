module
public import FeasibleLowerBounds.OliveiraPacking

/-! Apply the soundness theorem to the one-sorted sentence itself, then relate its tests to the ordinary two-sorted interpreter. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Ordinary
open FeasibleLowerBounds.TermTime (Std std_lt)
open FeasibleLowerBounds.TermTime.Bridge (mask mask_le member)
open Finset
open scoped Classical
noncomputable section
variable {n s : ℕ}

open Jerabek.Standard

theorem lift_env (ρ : FeasibleLowerBounds.TermTime.Data Γ) :
    ∃ η : Context TermTime.Agreement.B Γ, TermTime.Agreement.Paired η ρ := by
  induction Γ with
  | nil => exact ⟨ScopedEnv.empty,by constructor <;> intro i <;> cases i⟩
  | cons k Γ ih =>
    let τ : TermTime.Data Γ := ⟨fun i => ρ (.there i)⟩
    obtain ⟨η,h⟩ := ih τ
    cases k with
    | num =>
      refine ⟨ScopedEnv.cons (TermTime.Agreement.atN (ρ .here)) η,?_⟩
      constructor
      · intro i
        cases i with
        | here => exact TermTime.Agreement.index _
        | there i => exact h.nums i
      intro i
      cases i with
      | there i => exact h.strs i
    | str =>
      refine ⟨ScopedEnv.cons (ρ .here) η,?_⟩
      constructor
      · intro i
        cases i with
        | there i => exact h.nums i
      intro i
      cases i with
      | here => rfl
      | there i => exact h.strs i

theorem standard_atom (p : OpenFormula Γ) (ρ : TermTime.Data Γ)
    (η : Context TermTime.Agreement.B Γ) (h : TermTime.Agreement.Paired η ρ) :
    Pred.holds (M := ℕ) (Erase.pack Bootstrap.Ordinary.model.words η) (atom p) ↔
      p.Realize Std.toLFPInterp ρ := by
  rw [atom,Pred.holds,Body.one,Body.at_succ,Body.at_zero]
  let v : Vec ℕ Γ.length := Erase.pack Bootstrap.Ordinary.model.words η
  change Jerabek.run (M := ℕ) (compileTest p) v = 1 ↔ _
  rw [Standard.run_eq]
  exact (eval_test Bootstrap.Ordinary.model p η).trans (TermTime.Agreement.formula p h)

theorem unwind {p : OpenFormula Γ} {q : OpenFormula (.str :: Γ)}
    (A : Type) [L.Structure A] (h : A ⊨ lower p q) (v : Vec A Γ.length) :
    (atom p).holds v → ∃ x, (atom q).holds (prepend x v) := by
  simp only [lower,Sentence.Realize,BoundedFormula.realize_alls,
    show (default : Empty → A) = Empty.elim from Subsingleton.elim _ _,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex] at h
  intro he
  obtain ⟨x,hx⟩ := h v ((Pred.truth free v (atom p)).mpr he)
  have e := (Pred.truth (lifted free) (last v x) (atom q)).mp hx
  rw [val_lifted] at e
  exact ⟨x,e⟩

theorem meaning {p : OpenFormula Γ} {q : OpenFormula (.str :: Γ)}
    (h : Bound (lower p q)) : Meaning Std p q := by
  intro ρ hp
  obtain ⟨η,he⟩ := lift_env ρ
  let v : Vec ℕ Γ.length := Erase.pack Bootstrap.Ordinary.model.words η
  have hh := (FirstOrderProof.sound h.proof).realize_sentence ℕ
  obtain ⟨x,e⟩ := unwind ℕ hh v ((standard_atom p ρ η he).mpr hp)
  exact ⟨x,(standard_atom q _ _ (he.str (x := x) (y := x) rfl)).mp e⟩

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
