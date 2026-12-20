module
public import FeasibleLowerBounds.Oliveira43

/-! Ordinary interpretation of the output-depth result. The gate predicate on the packed circuit is equivalent to the original depth judgment at the output. -/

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

open FeasibleLowerBounds.TermTime.Bridge (pack literal gates power index depth recover)
local notation "D" => Ordered.matrix
variable (C : Parity.DAG) (n : ℕ)
local notation "ρ" => TermTime.Raw.data n (pack C n)

theorem valid_iff (hc : C.Ordered n) (d ℓ N : ℕ) :
    Cone.Valid Std ρ d ℓ N ↔ N ≤ n ∧ C.gates.length ≤ n^ℓ ∧ C.Depth n d C.output := by
  unfold Cone.Valid
  erw [TermTime.Bridge.size,literal,TermTime.Bridge.width,gates,power,index,std_lt]
  have h : (D).depth Std ρ d C.output ↔ C.Depth n d C.output :=
    ⟨recover C n hc hc.1,fun e => depth C n hc e hc.1⟩
  erw [h,and_iff_right (TermTime.Bridge.ordered C n hc),and_iff_right hc.1]
  rfl

theorem output_error {d ℓ a N : ℕ} {invert : Bool} (ha : 2 ≤ a)
    (h : Bound (Cone.sentence d ℓ a invert N)) (hn : N ≤ n) (hc : C.Ordered n)
    (hg : C.gates.length ≤ n^ℓ) (hd : C.Depth n d C.output) :
    ∃ l : List Bool, l.length = n ∧
      C.eval n (Parity.DAG.read l) ≠ Parity.DAG.target a n invert (Parity.DAG.read l) := by
  have hv := (valid_iff C n hc d ℓ N).mpr ⟨hn,hg,hd⟩
  obtain ⟨x,hx⟩ := meaning h ρ ((Cone.premise_iff Std ρ d ℓ N).mpr hv)
  obtain ⟨hl,he⟩ := (Cone.mismatch_iff Std ρ a invert x).mp hx
  erw [TermTime.Bridge.width C n] at hl
  have e := TermTime.Bridge.agrees C n hc (Cone.total Std ρ (TermTime.Bridge.ordered C n hc) x)
  refine ⟨TermTime.Raw.pad n x,by simp [TermTime.Raw.pad],?_⟩
  rw [TermTime.Bridge.read n x hl]
  intro bad
  apply he
  unfold AC.target
  erw [index C n,TermTime.Bridge.width C n]
  exact e.trans ((iff_of_eq (congrArg (· = true) bad)).trans
    (TermTime.Bridge.target n x ha invert).symm)

theorem outputVerified (d ℓ : ℕ) :
    ∃ N ≥ 1, Bound (Cone.sentence d ℓ 2 true N) ∧
      ∀ n ≥ N, ∀ C : Parity.DAG, C.Ordered n → C.gates.length ≤ n^ℓ → C.Depth n d C.output →
        ∃ l : List Bool, l.length = n ∧
          C.eval n (Parity.DAG.read l) ≠ decide (Parity.DAG.weight n (Parity.DAG.read l) % 2 = 1) := by
  obtain ⟨N,hN,h⟩ := Cone.problem43 d ℓ
  refine ⟨N,hN,h,fun _ hn C hc hg hd => ?_⟩
  obtain ⟨l,hl,he⟩ := output_error C _ (by decide) h hn hc hg hd
  rw [odd] at he
  exact ⟨l,hl,he⟩

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
