module
public import FeasibleLowerBounds.Powers

/-! A fixed input context with two markers and seven circuit strings. Every board can be supplied through this interface. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Inputs
abbrev Args := [Sort2.str,.str,.str,.str,.str,.str,.str,.str,.str]
def marker : LFPStrTerm Args := .svar .here
def size : LFPStrTerm Args := .svar (.there .here)
def tag : LFPStrTerm Args := .svar (.there (.there .here))
def left : LFPStrTerm Args := .svar (.there (.there (.there .here)))
def right : LFPStrTerm Args := .svar (.there (.there (.there (.there .here))))
def firstOn : LFPStrTerm Args := .svar (.there (.there (.there (.there (.there .here)))))
def firstSet : LFPStrTerm Args := .svar (.there (.there (.there (.there (.there (.there .here))))))
def secondOn : LFPStrTerm Args := .svar (.there (.there (.there (.there (.there (.there (.there .here)))))))
def secondSet : LFPStrTerm Args := .svar (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))

def width := LFPNumTerm.len marker
def desc : Description Args :=
  ⟨.len size,tag,left,right,firstOn,firstSet,secondOn,secondSet⟩

def graph (q : ℕ) := desc.selector width q
def main (q : ℕ) := desc.claim width q
def powers (ℓ N : ℕ) := desc.fixedClaim width ℓ N

theorem main_valid {q : ℕ} (hq : 2 ≤ q) (M : VPVModel.{u}) (ρ : Context M Args) :
    (main q).Realize M.toLFPInterp ρ := desc.claim_valid width q M ρ hq

theorem powers_valid (ℓ : ℕ) :
    ∃ N : ℕ, ∀ (M : VPVModel.{u}) (ρ : Context M Args), (powers ℓ N).Realize M.toLFPInterp ρ := by
  obtain ⟨N,h⟩ := Description.fixed_power.{u} ℓ
  exact ⟨N,h desc width⟩

variable (M : VPVModel.{u}) (w : M.Num) (J : Board M)
def supply : Context M Args :=
  ScopedEnv.cons (Count.allOnes M w) (ScopedEnv.cons (Count.allOnes M J.D.H)
    (ScopedEnv.cons J.D.tag (ScopedEnv.cons J.D.L (ScopedEnv.cons J.D.R
      (ScopedEnv.cons J.left.mask (ScopedEnv.cons J.left.entries
        (ScopedEnv.cons J.right.mask (Count.on M J.right.entries))))))))

local notation "E" => M.toLFPInterp
local notation "ρ" => supply M w J
theorem width_eq : width.eval E ρ = w := Partial.length_ones M (.var .here) (num1 M w)
theorem height_eq : desc.H.eval E ρ = J.D.H :=
  Partial.length_ones M (.var .here) (num1 M J.D.H)

theorem read_eq : desc.read M ρ = J := by
  rw [Description.read,height_eq]
  rfl

theorem error {q : ℕ} (hq : 2 ≤ q) (hw : M.le (Small.num M (Estimate.threshold q)) w)
    (hv : J.valid w) (hs : Estimate.small M w J.D.H q) :
    J.error w (q+1) ((graph q).eval E ρ) := by
  have ht := desc.lower_bound width q M ρ hq
  simp only [Description.valid_spec,Description.yes_spec,Graph.test_spec,read_eq,width_eq,height_eq] at ht
  exact ht hw hv hs

theorem fixed_error (ℓ : ℕ) : ∃ N : ℕ, ∀ (M : VPVModel.{u}) (w : M.Num) (J : Board M),
    M.le (Small.num M N) w → J.valid w → M.le J.D.H (Descent.pow M w ℓ) →
    J.error w (max 2 ℓ+1) ((graph (max 2 ℓ)).eval M.toLFPInterp (supply M w J)) := by
  obtain ⟨N,h⟩ := Estimate.uniform.{u} ℓ
  refine ⟨N,fun M w J hw hv hs => ?_⟩
  obtain ⟨ht,hc⟩ := h M w J.D.H hw hs
  exact error M w J (Nat.le_max_left _ _) ht hv hc

end Inputs

end Internal
end FeasibleLowerBounds
