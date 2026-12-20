module
public import FeasibleLowerBounds.WideClaim

/-! Problem 4.4 with unbounded AND and OR gates. The proof uses a polynomial binary expansion, and the statement reads back as direct unbounded gate semantics. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Wide

theorem no_circuit (M : VPVModel.{0}) (ℓ k N : ℕ) :
    Meaning M (premise ℓ N) (check k) ↔
      ∀ n, M.le (Small.num M N) n → ∀ D : Circuit M, admissible D n ℓ → ¬Computes D n k := by
  constructor
  · intro h n hn D hd hc
    let ρ := supply M n D
    have hp := (premise_iff M ρ ℓ N).mpr (by
      unfold ρ; rw [width_supply,read_supply]; exact ⟨hn,hd⟩)
    obtain ⟨G,hG⟩ := h ρ hp
    have he := (check_iff M ρ k G).mp hG
    unfold ρ at he
    rw [width_supply,read_supply] at he
    exact he.2 (hc G he.1)
  intro h η hp
  obtain ⟨hn,hd⟩ := (premise_iff M η ℓ N).mp hp
  have he := h _ hn _ hd
  unfold Computes at he
  simp only [not_forall,exists_prop] at he
  obtain ⟨G,hG⟩ := he
  exact ⟨G,(check_iff M η k G).mpr hG⟩

theorem proof (ℓ : ℕ) : ∃ N, Bound (sentence ℓ (cliqueSize ℓ) N) := by
  obtain ⟨N,hN⟩ := obstruction ℓ
  exact ⟨N,finish (derive _ _ (by simp [Params]) (fun M => (no_circuit M _ _ _).mpr (hN M)))⟩

end Wide

theorem wide_iff (A : Type) [L.Structure A] [A ⊨ Fragment] (ℓ k N : ℕ) :
    A ⊨ Wide.sentence ℓ k N ↔
      let M := (reduct A).internal
      ∀ n, M.le (Small.num M N) n → ∀ D : Wide.Circuit M,
        Wide.admissible D n ℓ → ¬Wide.Computes D n k :=
  (lower_iff _ _ A (by simp [Wide.Params])).trans (Wide.no_circuit _ _ _ _)

theorem problem44 (ℓ : ℕ) : ∃ k ≥ 3, ∃ N, Bound (Wide.sentence ℓ k N) :=
  ⟨Wide.cliqueSize ℓ,by unfold Wide.cliqueSize Wide.exponent; omega,Wide.proof ℓ⟩

end FeasibleLowerBounds.Internal.Oliveira
