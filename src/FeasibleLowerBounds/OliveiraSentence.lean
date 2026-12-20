module
public import FeasibleLowerBounds.TermValidity

/-! A lower bound as an actual first-order sentence. The sole existential variable is the counterexample. The sentence contains only the premise and the independent error test. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

def atom (p : OpenFormula Γ) : Pred Γ.length := .eq (compile (compileTest p)) .one

def lower (p : OpenFormula Γ) (q : OpenFormula (.str :: Γ)) : L.Sentence :=
  (BoundedFormula.imp ((atom p).render free) (.ex ((atom q).render (lifted free)))).alls

def Meaning (B : VPVModel.{0}) (p : OpenFormula Γ) (q : OpenFormula (.str :: Γ)) :=
  ∀ η : Context B Γ, p.Realize B.toLFPInterp η →
    ∃ x : B.Str, q.Realize B.toLFPInterp (ScopedEnv.cons x η)

variable (p : OpenFormula Γ) (q : OpenFormula (.str :: Γ))
variable (A : Type) [L.Structure A] [A ⊨ Fragment]
local notation "P" => reduct A
local notation "B" => Presentation.internal (reduct A)

theorem atom_iff (η : Context (reduct A).internal Γ) :
    Pred.holds (M := A) (Erase.pack (P).words η) (atom p) ↔ p.Realize (B).toLFPInterp η := by
  rw [atom,Pred.holds,Body.one,Body.at_succ,Body.at_zero]
  exact eval_test P p η

theorem lower_iff (hΓ : ∀ s ∈ Γ, s = Sort2.str) :
    A ⊨ lower p q ↔ Meaning B p q := by
  simp only [lower,Sentence.Realize,BoundedFormula.realize_alls,
    show (default : Empty → A) = Empty.elim from Subsingleton.elim _ _,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex]
  have yes (u : Vec A Γ.length) (x : A) :
      realizes (last u x) ((atom q).render (lifted free)) ↔ (atom q).holds (prepend x u) := by
    rw [Pred.truth,val_lifted]
    rfl
  constructor
  · intro h η hp
    let u : Vec A Γ.length := Erase.pack (P).words η
    obtain ⟨x,hx⟩ := h u ((Pred.truth free u (atom p)).mpr ((atom_iff p A η).mpr hp))
    exact ⟨x,(atom_iff q A (ScopedEnv.cons x η)).mp ((yes u x).mp hx)⟩
  intro h u hu
  obtain ⟨η,rfl⟩ := Erase.strings (P).words hΓ u
  obtain ⟨x,hx⟩ := h η ((atom_iff p A η).mp ((Pred.truth free _ (atom p)).mp hu))
  exact ⟨x,(yes _ x).mpr ((atom_iff q A (ScopedEnv.cons x η)).mpr hx)⟩

theorem derive (hΓ : ∀ s ∈ Γ, s = Sort2.str) (h : ∀ M : VPVModel.{0}, Meaning M p q) :
    Proves Fragment (lower p q) := by
  apply FirstOrderProof.complete
  apply Theory.models_sentence_iff.mpr
  intro D
  exact (lower_iff p q D hΓ).mpr (h _)

/-- Each instance has a finite derivation using only axioms of the smaller fragment. -/
structure Bound (φ : L.Sentence) : Prop where
  proof : Proves PV₁ φ
  finite : ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ Fragment ∧ Proves (S : L.Theory) φ

theorem finish {φ : L.Sentence} (h : Proves Fragment φ) : Bound φ :=
  ⟨h.mono fragment_subset,h.support⟩

end FeasibleLowerBounds.Internal.Oliveira
