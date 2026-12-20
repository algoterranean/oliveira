module
public import FeasibleLowerBounds.OrderedNetwork

/-! Read signed network transitions as ordinary Boolean AND, OR and collapsed inversion. Empty fan-in has the usual semantics. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Ordered
open Weighted.Data (shift shift_matches)
open Link Network
variable (C : Ordered Γ)
variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => C.width.eval E ρ
local notation "g" => C.gates.eval E ρ
local notation "b" => M.add w (num M 2)
local notation "s" => M.add b g
local notation "T" => C.edges.eval E ρ
local notation "K" => C.neg.eval E ρ
local notation "A" => C.conj.eval E ρ
local notation "U" => Chain.atRow M s K T
local notation "D" => network C

open Classical in
noncomputable def gateValue (i : M.Num) (f : M.Num → Prop) :=
  if M.bit A i then (∀ j, M.lt j s → M.bit T (coord M s i j) → f j)
  else (∃ j, M.lt j s ∧ M.bit T (coord M s i j) ∧ f j)

def source (i : M.Num) (Z : M.Str) := (M.lt i w ∧ M.bit Z i) ∨ i = M.add w M.one

def eval (d : ℕ) (Z : M.Str) (i : M.Num) := Network.run M D ρ d i Z

theorem next (d : ℕ) (Z : M.Str) {i : M.Num} (hi : M.lt i s) :
    C.eval M ρ (d+1) Z i ↔
      toggle (M.le b i ∧ (M.bit K i → M.bit (U i) s) ∧ (¬M.bit K i → M.bit A i))
        (∃ j, M.lt j s ∧ ((¬M.le b i → i = j) ∧
          (M.le b i → (M.bit K i → M.bit (U i) j) ∧ (¬M.bit K i → M.bit T (coord M s i j)))) ∧
          toggle (M.le b i ∧ ¬M.bit K i ∧ M.bit A i) (C.eval M ρ d Z j)) := by
  rw [eval,Network.run]
  unfold Network.accept
  rw [show (Network.wires D).eval E ρ = s from size_spec M C ρ]
  apply not_congr
  refine iff_congr (outgoing_iff M C ρ hi) (exists_congr fun j => and_congr_right fun hj => ?_)
  exact and_congr (edge_iff M C ρ hi hj) (not_congr (iff_congr (incoming_iff M C ρ hi hj) Iff.rfl))

theorem input (d : ℕ) (Z : M.Str) {i : M.Num} (hi : M.lt i s) (hb : ¬M.le b i) :
    C.eval M ρ d Z i ↔ C.source M ρ i Z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [next M C ρ d Z hi]
    simp [hb,toggle,hi,ih]

theorem logic (d : ℕ) (Z : M.Str) {i : M.Num} (hi : M.lt i s) (hb : M.le b i)
    (hn : ¬M.bit K i) :
    C.eval M ρ (d+1) Z i ↔ C.gateValue M ρ i (C.eval M ρ d Z) := by
  rw [next M C ρ d Z hi]
  by_cases hc : M.bit A i
  · simp [gateValue,Network.toggle,hb,hn,hc]
  simp [gateValue,Network.toggle,hb,hn,hc]

theorem inverter (d : ℕ) (Z : M.Str) {i : M.Num} (hi : M.lt i s) (hb : M.le b i)
    (hn : M.bit K i) :
    C.eval M ρ (d+1) Z i ↔ toggle (M.bit (U i) s)
      (∃ j, M.lt j s ∧ M.bit (U i) j ∧ C.eval M ρ d Z j) := by
  rw [next M C ρ d Z hi]
  simp [Network.toggle,hb,hn]

end Ordered


end FeasibleLowerBounds.Internal.Restriction
