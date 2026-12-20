module
public import FeasibleLowerBounds.WideSemantics

/-! The arity budget permits one occurrence of every possible graph input, each earlier gate, and both constants. The extra output row is free. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Wide
open Link
variable {M : VPVModel.{0}}

open Descent _root_.FeasibleLowerBounds.Internal.Small

def limit (M : VPVModel.{0}) (n g : M.Num) :=
  M.add (M.add (M.mul n n) g) (num M 2)

def cost (ℓ : ℕ) : Poly :=
  let p := Poly.power .X ℓ
  .mul (.add p (.c 1)) (.add (.add (.add (.mul .X .X) p) (.c 2)) (.c 1))

def exponent (ℓ : ℕ) := ℓ + max 2 ℓ + 1
def cliqueSize (ℓ : ℕ) := exponent ℓ + 1

theorem coeff (ℓ : ℕ) : (cost ℓ).coeff = 10 := by
  simp [cost,Poly.coeff]

theorem degree (ℓ : ℕ) : (cost ℓ).deg + 1 = exponent ℓ := by
  simp [cost,Poly.deg,exponent]

theorem size_bound (D : Circuit M) (n : M.Num) (ℓ : ℕ)
    (hn : M.le (num M 10) n) (hg : M.le D.last (Descent.pow M n ℓ))
    (hb : M.le D.endSlot (limit M n D.last)) :
    M.le (expand D).D.H (Descent.pow M n (exponent ℓ)) := by
  have hp := M.le_trans (numPos M (a := 10) (by decide)) hn
  have h : M.le D.height ((cost ℓ).val M n) := by
    simp only [cost,Poly.val,Small.one]
    exact mulMonoBoth M (addMono M hg (reflN M _))
      (addMono M (M.le_trans hb (addMono M (addMono M (reflN M _) hg) (reflN M _))) (reflN M _))
  rw [size,← degree]
  apply M.le_trans (M.le_trans h (Poly.bound M hp _))
  rw [coeff,Descent.pow,mulComm M (Descent.pow M n _)]
  exact mulMonoR M hn _

def admissible (D : Circuit M) (n : M.Num) (ℓ : ℕ) :=
  M.le D.last (Descent.pow M n ℓ) ∧ M.le D.endSlot (limit M n D.last) ∧ D.valid n

def Computes (D : Circuit M) (n : M.Num) (k : ℕ) :=
  ∀ G, Graph.simple M n G → (accepts D n G ↔ Graph.has M n G k)

theorem obstruction (ℓ : ℕ) :
    ∃ N : ℕ, ∀ (A : VPVModel.{0}) (n : A.Num), A.le (num A N) n →
      ∀ D : Circuit A, admissible D n ℓ → ¬Computes D n (cliqueSize ℓ) := by
  obtain ⟨m,hm⟩ := Inputs.fixed_error.{0} (exponent ℓ)
  refine ⟨max m 10,?_⟩
  intro A n hn D h hc
  have above (x : ℕ) (hx : x ≤ max m 10) := A.le_trans ((Small.le_iff A).mpr hx) hn
  obtain ⟨Gsimple,err⟩ := hm A n (expand D) (above m (le_max_left ..)) ((legal _ _).mpr h.2.2)
    (size_bound D n ℓ (above 10 (le_max_right ..)) h.1 h.2.1)
  have he : max 2 (exponent ℓ) = exponent ℓ := by unfold exponent; omega
  rw [he] at err Gsimple
  exact err ((correct D n _).trans (hc _ Gsimple))

end Wide

end FeasibleLowerBounds.Internal.Oliveira
