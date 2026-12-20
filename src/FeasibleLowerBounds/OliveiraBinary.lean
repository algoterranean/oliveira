module
public import FeasibleLowerBounds.OliveiraBoard

/-! The binary sentence also yields a lower bound on the original inductive circuits, at the sharper binary parameter k and with no increase in gate count. -/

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

namespace Chrono
variable (C : FeasibleLowerBounds.Circuit n s)

theorem output {G : ℕ} (hg : Graph.simple Std n G) :
    (board C).yes n G ↔ C.value (adj n G) := by
  have hv := read C.net (Nat.le_refl s) (adj n G) (bit (bits C G))
    (fun i _ => row_equation C hg i)
  have ef : first C s = wire (Nat.le_refl s) C.out := ite_eq_left rfl
  have ho := port (first C) (Nat.lt_succ_self s) (Nat.le_refl s)
    (by rw [ef]; exact before _ _) hg (bits C G)
  rw [ef] at ho
  exact ho.trans (value (Nat.le_refl s) _ _ _ _ hv)

theorem counterexample {ℓ k N : ℕ} (h : Bound (Binary.sentence ℓ k N))
    (hn : N ≤ n) (hs : s ≤ n^ℓ) :
    ∃ g, Simple n g ∧ ¬(C.value g ↔ FeasibleLowerBounds.Clique n k g) := by
  have hm := (Binary.no_circuit Std ℓ k N).mp (meaning h)
  have he := hm n (by erw [TermTime.Bridge.literal]; exact hn) (board C) (valid C)
    (by erw [TermTime.Bridge.power]; exact hs)
  unfold Binary.Computes at he
  simp only [not_forall,exists_prop] at he
  obtain ⟨G,hg,he⟩ := he
  exact ⟨adj n G,simple hg,fun h => he ((output C hg).trans (h.trans (clique n G k).symm))⟩

end Chrono

theorem binaryVerified (ℓ : ℕ) :
    let k := max 2 ℓ + 1
    ∃ N, Bound (Binary.sentence ℓ k N) ∧
      ∀ n ≥ N, ∀ s ≤ n^ℓ, ∀ C : FeasibleLowerBounds.Circuit n s,
        ∃ g, Simple n g ∧ ¬(C.value g ↔ FeasibleLowerBounds.Clique n k g) := by
  obtain ⟨N,h⟩ := Binary.proof ℓ
  exact ⟨N,h,fun _ hn _ hs C => Chrono.counterexample C h hn hs⟩

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
