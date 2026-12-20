module
public import FeasibleLowerBounds.WordModel

/-! Conditional transfer to the one-carrier word language. Discharging the word laws in a particular presentation of PV₁ is separate. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Erase
theorem strings (A : Ops.{0}) (h : ∀ s ∈ Γ, s = Sort2.str) (v : Vec A.W Γ.length) :
    ∃ ρ : Context A Γ, pack A ρ = v := by
  induction Γ with
  | nil => exact ⟨ScopedEnv.empty,funext fun i => Fin.elim0 i⟩
  | cons s Γ ih =>
    obtain rfl := h s (List.mem_cons_self ..)
    obtain ⟨ρ,hρ⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (fun i => v i.succ)
    refine ⟨ScopedEnv.cons (v 0) ρ,?_⟩
    rw [pack_str,hρ]
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [push]

theorem transfer {p : OpenFormula Γ} (h : Ground.Provable p) (hs : ∀ s ∈ Γ, s = Sort2.str)
    (A : Ops.{0}) (L : Laws A) (v : Vec A.W Γ.length) :
    (prop p).holds A v := by
  obtain ⟨ρ,rfl⟩ := strings A hs v
  exact (prop_spec L ρ p).mpr (Ground.sound (model L) ρ h)
end Erase

def selector (q : ℕ) : Expr 9 := Erase.str (Inputs.graph q)
def claim (q : ℕ) : Test 9 := Erase.prop (Inputs.main q)
def fixed (ℓ N : ℕ) : Test 9 := Erase.prop (Inputs.powers ℓ N)

theorem only_words : ∀ s ∈ Inputs.Args, s = Sort2.str := by simp [Inputs.Args]

theorem main {q : ℕ} (hq : 2 ≤ q) (A : Ops.{0}) (L : Laws A) (v : Vec A.W 9) :
    (claim q).holds A v :=
  Erase.transfer (Inputs.main_proof hq) only_words A L v

theorem powers (ℓ : ℕ) :
    ∃ N : ℕ, ∀ (A : Ops.{0}), Laws A → ∀ v : Vec A.W 9, (fixed ℓ N).holds A v := by
  obtain ⟨N,h⟩ := Inputs.powers_proof ℓ
  exact ⟨N,Erase.transfer h only_words⟩

theorem circuit_error (A : Ops.{0}) (L : Laws A) (w : (Erase.model L).Num)
    (J : Board (Erase.model L)) {q : ℕ} (hq : 2 ≤ q)
    (hw : (Erase.model L).le (Small.num (Erase.model L) (Estimate.threshold q)) w)
    (hv : J.valid w) (hs : Estimate.small (Erase.model L) w J.D.H q) :
    J.error w (q+1) ((selector q).eval A (Erase.pack A (Inputs.supply (Erase.model L) w J))) := by
  have he := Erase.str_spec L (Inputs.supply (Erase.model L) w J) (Inputs.graph q)
  exact Eq.mpr (congrArg (J.error w (q+1)) he) (Inputs.error _ _ _ hq hw hv hs)

end Word

end Internal
end FeasibleLowerBounds
