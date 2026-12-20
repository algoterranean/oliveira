module
public import FeasibleLowerBounds.OrderedDepth

/-! The bounded-round evaluator produces a Boolean trace satisfying every gate of the original DAG, including NOT gates before normalization. -/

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

def trace (d : ℕ) (Z : LFPStrTerm Γ) :=
  Mark.term C.size (C.network.compile (2*d+1) shift (.var .here) (shift.strT Z))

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

def evaluates (Z Y : M.Str) := ∀ i, M.lt i s →
  (¬M.le b i → (M.bit Y i ↔ C.source M ρ i Z)) ∧
  (M.le b i → M.bit K i → (M.bit Y i ↔ ¬M.bit Y (Chain.child M s T i))) ∧
  (M.le b i → ¬M.bit K i → (M.bit Y i ↔ C.gateValue M ρ i (M.bit Y)))

theorem gate_congr {i : M.Num} {f h : M.Num → Prop}
    (he : ∀ j, M.lt j s → M.bit T (coord M s i j) → (f j ↔ h j)) :
    C.gateValue M ρ i f ↔ C.gateValue M ρ i h := by
  rw [gateValue,gateValue]
  split
  · exact forall_congr' fun j => imp_congr_right fun hj => imp_congr_right (he j hj)
  exact exists_congr fun j => and_congr_right fun hj => and_congr_right (he j hj)

theorem trace_iff (d : ℕ) (Z : LFPStrTerm Γ) {i : M.Num} (hi : M.lt i s) :
    M.bit ((C.trace d Z).eval E ρ) i ↔ C.eval M ρ (2*d+1) (Z.eval E ρ) i := by
  rw [trace,Mark.spec,Mark.bit,size_spec,and_iff_right hi,
    compile_iff M _ ρ _ (shift_matches M ρ i),(shift_matches M ρ i).evalS]
  rfl

def fromChain (d : ℕ) (Z : M.Str) (i : M.Num) :=
  toggle (M.bit (U i) s) (∃ j, M.lt j s ∧ M.bit (U i) j ∧ C.eval M ρ (2*d+1) Z j)

theorem collapse_at (d : ℕ) (h : C.ordered M ρ) (Z : M.Str) {i : M.Num} (hi : M.lt i s)
    (hd : C.depth M ρ d i) :
    C.eval M ρ (2*d+1) Z i ↔ C.fromChain M ρ d Z i := by
  by_cases hn : M.bit K i
  · have hb := ((h i hi).1 hn).1
    exact (settle M C ρ Z d _ hi hd _ le_rfl).symm.trans
      (inverter M C ρ _ Z hi hb hn)
  have hu : ¬M.bit (U i) s := fun e => hi.2
    ((Chain.base M s K T hi hn (succN M s)).mp e).symm
  simp only [fromChain,toggle,hu,false_iff,not_not]
  constructor
  · exact fun e => ⟨i,hi,(Chain.base M s K T hi hn (ltLe M hi (succN M s).1)).mpr rfl,e⟩
  rintro ⟨j,hj,hx,he⟩
  rw [← (Chain.base M s K T hi hn (ltLe M hj (succN M s).1)).mp hx]
  exact he

theorem collapse (d : ℕ) (h : C.ac M ρ d) (Z : M.Str) {i : M.Num} (hi : M.lt i s) :
    C.eval M ρ (2*d+1) Z i ↔ C.fromChain M ρ d Z i :=
  collapse_at M C ρ d h.1 Z hi (h.2 i hi)

theorem not_gate_at (d : ℕ) (h : C.ordered M ρ) (Z : M.Str) {i : M.Num} (hi : M.lt i s)
    (hd : C.depth M ρ d i) (hn : M.bit K i) : C.eval M ρ (2*d+1) Z i ↔ ¬C.eval M ρ (2*d+1) Z (Chain.child M s T i) := by
  have hc := ((h _ hi).1 hn).2.1
  rw [collapse_at M C ρ d h Z hi hd,
    collapse_at M C ρ d h Z (ltLe M hc hi.1) ((depth_not M C ρ h hi hn d).mp hd),
    fromChain,fromChain,
    Chain.opposite M s K T hi hn hc]
  have e : (∃ j, M.lt j s ∧ M.bit (U i) j ∧ C.eval M ρ (2*d+1) Z j) ↔
      ∃ j, M.lt j s ∧ M.bit (U (Chain.child M s T i)) j ∧ C.eval M ρ (2*d+1) Z j :=
    exists_congr fun j => and_congr_right fun hj => and_congr (Chain.source M s K T hi hn hc hj) Iff.rfl
  rw [e]
  have aux (p q : Prop) : toggle (¬p) q ↔ ¬toggle p q := by
    by_cases hp : p <;> simp [toggle,hp]
  exact aux _ _

theorem not_gate (d : ℕ) (h : C.ac M ρ d) (Z : M.Str) {i : M.Num} (hi : M.lt i s)
    (hn : M.bit K i) : C.eval M ρ (2*d+1) Z i ↔ ¬C.eval M ρ (2*d+1) Z (Chain.child M s T i) :=
  not_gate_at M C ρ d h.1 Z hi (h.2 i hi) hn

theorem faithful (d : ℕ) (h : C.ac M ρ d) (Z : LFPStrTerm Γ) :
    C.evaluates M ρ (Z.eval E ρ) ((C.trace d Z).eval E ρ) := by
  intro i hi
  rw [trace_iff M C ρ d Z hi]
  refine ⟨fun hb => input M C ρ _ _ hi hb,?_,?_⟩
  · intro _ hn
    rw [trace_iff M C ρ d Z (ltLe M ((h.1 _ hi).1 hn).2.1 hi.1)]
    exact not_gate M C ρ d h _ hi hn
  intro hb hn
  apply (settle M C ρ (Z.eval E ρ) d i hi (h.2 i hi) _ le_rfl).symm.trans
  apply (logic M C ρ _ _ hi hb hn).trans
  exact gate_congr M C ρ fun _ hj _ => (trace_iff M C ρ d Z hj).symm

end Ordered


end FeasibleLowerBounds.Internal.Restriction
