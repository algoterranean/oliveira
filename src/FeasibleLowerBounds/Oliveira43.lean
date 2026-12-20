module
public import FeasibleLowerBounds.OliveiraOutput

/-! Output-depth form of Oliveira 4.3. The same derivation works for all fixed moduli at least two, in either polarity. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Cone
open Link
open Weighted.Data (shift_matches)
open Ordered (wire every)
open _root_.FeasibleLowerBounds.Internal.Small (num)
variable (M : VPVModel.{0}) (η : Context M Ordered.Six)
local notation "D" => Ordered.matrix
local notation "E" => M.toLFPInterp
local notation "w" => Ordered.matrix.width.eval E η
local notation "g" => Ordered.matrix.gates.eval E η
local notation "b" => M.add w (num M 2)
local notation "s" => M.add b g
local notation "o" => Ordered.output.eval E η
local notation "T" => Ordered.matrix.edges.eval E η
local notation "K" => Ordered.matrix.neg.eval E η

theorem wrong (d ℓ a : ℕ) (invert : Bool) (ha : 2 ≤ a) {N : ℕ} (hv : Valid M η d ℓ N)
    (hr : ∀ j, j ≤ 2*d+1 → Schedule.Ready M w s (iter M w j) (2*d+1) (Ordered.degree ℓ) a) :
    ¬Computes M η a invert := by
  rw [computes_iff M η hv]
  obtain ⟨_,_,hi,ho,hd⟩ := hv
  have hs : (Network.wires (D).network).eval E η = s := Ordered.size_spec M D η
  have h := Network.correct M (D).network Ordered.output (2*d+1) (Ordered.degree ℓ) a invert η
    ha (by rw [hs]; exact hi) (by rw [hs]; exact hr)
  obtain ⟨hl,he⟩ := (Network.error_iff M (D).network Ordered.output _ _ _ _ η).mp h
  intro good
  exact he ((agrees M η ho d _ _ hi hd).trans (good _ hl))

theorem proof (d ℓ a : ℕ) (invert : Bool) (ha : 2 ≤ a) :
    ∃ N ≥ 1, Bound (sentence d ℓ a invert N) := by
  obtain ⟨m,hm⟩ := Schedule.uniform_ready.{0} (2*d+1) (Ordered.degree ℓ) a
  let N := max m (max 1 (Ordered.wirePoly ℓ).coeff)
  refine ⟨N,by unfold N; omega,finish (derive _ _ (by simp [Ordered.Six]) ?_)⟩
  intro B
  apply (no_circuit B d ℓ a invert N).mpr
  intro ρ hv
  have below (j : ℕ) (hj : j ≤ N) := B.le_trans ((Small.le_iff B).mpr hj) hv.1
  have hp := B.le_trans (numPos B (a := 1) le_rfl) (below 1 (by unfold N; omega))
  have hs := Ordered.wires_le B D ℓ ρ hp (below _ (by unfold N; omega)) hv.2.1
  exact wrong B ρ d ℓ a invert ha hv (hm B _ _ (below m (by unfold N; omega)) hs)

theorem iff_models (A : Type) [L.Structure A] [A ⊨ Fragment] (d ℓ a : ℕ) (invert : Bool) (N : ℕ) :
    A ⊨ sentence d ℓ a invert N ↔
      let B := (reduct A).internal
      ∀ ρ : Context B Ordered.Six, Valid B ρ d ℓ N → ¬Computes B ρ a invert :=
  (lower_iff _ _ A (by simp [Ordered.Six])).trans (no_circuit _ _ _ _ _ _)

theorem problem43 (d ℓ : ℕ) : ∃ N ≥ 1, Bound (sentence d ℓ 2 true N) :=
  proof d ℓ 2 true (by decide)

end Cone

end FeasibleLowerBounds.Internal.Oliveira
