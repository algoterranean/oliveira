module
public import FeasibleLowerBounds.OliveiraDAG

/-! Recover the ordinary lower bounds directly from soundness of the displayed first-order sentences, with identical parameters and thresholds. -/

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

open FeasibleLowerBounds.TermTime (Bridge.values)

theorem ac_error {d ℓ a N : ℕ} {invert : Bool} (ha : 2 ≤ a)
    (h : Bound (AC.sentence d ℓ a invert N)) (C : Parity.DAG) (hn : N ≤ n)
    (hc : C.AC n d) (hg : C.gates.length ≤ n^ℓ) :
    ∃ l : List Bool, l.length = n ∧
      C.eval n (Parity.DAG.read l) ≠ Parity.DAG.target a n invert (Parity.DAG.read l) := by
  let ρ := TermTime.Raw.data n (TermTime.Bridge.pack C n)
  have hp := TermTime.Bridge.premise C n hn hc hg
  obtain ⟨x,hx⟩ := meaning h ρ hp
  obtain ⟨hl,he⟩ := (AC.mismatch_iff Std ρ d a invert x).mp hx
  have ht := (AC.premise_iff Std ρ d ℓ N).mp hp
  have hy := TermTime.Bridge.evaluates C n hc.1 x
  have e := AC.agrees Std ρ ht.2.2.2 ht.2.2.1 hy
  erw [TermTime.Bridge.index C n] at e
  erw [TermTime.Bridge.width C n] at hl
  refine ⟨TermTime.Raw.pad n x,by simp [TermTime.Raw.pad],?_⟩
  rw [TermTime.Bridge.read n x hl]
  intro bad
  apply he
  unfold AC.target
  erw [TermTime.Bridge.width C n]
  exact e.trans ((TermTime.Bridge.agrees C n hc.1 hy).trans
    ((iff_of_eq (congrArg (· = true) bad)).trans (TermTime.Bridge.target n x ha invert).symm))

theorem odd (x : Parity.Bits) :
    Parity.DAG.target 2 n true x = decide (Parity.DAG.weight n x % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one (Parity.DAG.weight n x) with e | e <;>
    simp [Parity.DAG.target,Parity.DAG.modTest,e]

theorem parityVerified (d ℓ : ℕ) :
    ∃ N, Bound (parity d ℓ N) ∧ ∀ n ≥ N, ∀ C : Parity.DAG, C.AC n d →
      C.gates.length ≤ n^ℓ → ∃ l : List Bool, l.length = n ∧
        C.eval n (Parity.DAG.read l) ≠ decide (Parity.DAG.weight n (Parity.DAG.read l) % 2 = 1) := by
  obtain ⟨N,h⟩ := problem43 d ℓ
  refine ⟨N,h,fun _ hn C hc hg => ?_⟩
  obtain ⟨l,hl,he⟩ := ac_error (a := 2) (by decide) h C hn hc hg
  rw [odd] at he
  exact ⟨l,hl,he⟩

theorem cliqueVerified (ℓ : ℕ) :
    ∃ k ≥ 3, ∃ N, Bound (Wide.sentence ℓ k N) ∧
      ∀ n ≥ N, ∀ s ≤ n^ℓ, ∀ C : DAG n s,
        ∃ g, Simple n g ∧ ¬(C.Accepts g ↔ FeasibleLowerBounds.Clique n k g) := by
  obtain ⟨k,hk,N,h⟩ := problem44 ℓ
  exact ⟨k,hk,N,h,fun _ hn _ hs C => C.counterexample h hn hs⟩

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
