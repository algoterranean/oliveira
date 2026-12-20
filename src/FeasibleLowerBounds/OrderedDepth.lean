module
public import FeasibleLowerBounds.OrderedSemantics

/-! The depth equations charge AND and OR only. Two rounds per logic layer plus one initial round suffice for stability. -/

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

def ordered := ∀ i, M.lt i s →
  (M.bit K i → M.le b i ∧ M.lt (Chain.child M s T i) i ∧
    ∀ j, M.lt j s → (M.bit T (coord M s i j) ↔ j = Chain.child M s T i)) ∧
  (M.le b i → ∀ j, M.lt j s → M.bit T (coord M s i j) → M.lt j i)

def below (i : M.Num) (p : M.Num → Prop) :=
  ∀ j, M.lt j s → M.bit T (coord M s i j) → p j

def through (i : M.Num) (p : M.Num → Prop) :=
  ∀ j, M.lt j s → M.bit (U i) j → ¬M.bit K j ∧ p j

def depth : ℕ → M.Num → Prop
  | 0, i => C.through M ρ i (fun j => ¬M.le b j)
  | d+1, i => C.through M ρ i (fun j => M.le b j → C.below M ρ j (depth d))

def ac (d : ℕ) := C.ordered M ρ ∧ ∀ i, M.lt i s → C.depth M ρ d i

theorem at_source {i : M.Num} (hi : M.lt i s) (hn : ¬M.bit K i) (p : M.Num → Prop) :
    C.through M ρ i p ↔ p i := by
  refine ⟨fun h => (h i hi ((Chain.base M s K T hi hn (ltLe M hi (succN M s).1)).mpr rfl)).2,?_⟩
  intro h j hj e
  obtain rfl := (Chain.base M s K T hi hn (ltLe M hj (succN M s).1)).mp e
  exact ⟨hn,h⟩

theorem depth_input (ho : C.ordered M ρ) (d : ℕ) {i : M.Num} (hi : M.lt i s) (hb : ¬M.le b i) :
    C.depth M ρ d i := by
  have hn : ¬M.bit K i := fun h => hb ((ho i hi).1 h).1
  cases d with
  | zero => exact (at_source M C ρ hi hn _).mpr hb
  | succ d => exact (at_source M C ρ hi hn _).mpr (fun h => (hb h).elim)

theorem depth_logic {i : M.Num} (hi : M.lt i s) (hb : M.le b i) (hn : ¬M.bit K i) (d : ℕ) :
    C.depth M ρ (d+1) i ↔ C.below M ρ i (C.depth M ρ d) := by
  rw [depth,at_source M C ρ hi hn,imp_iff_right hb]

theorem depth_not (ho : C.ordered M ρ) {i : M.Num} (hi : M.lt i s) (hn : M.bit K i) (d : ℕ) :
    C.depth M ρ d i ↔ C.depth M ρ d (Chain.child M s T i) := by
  have hx (p : M.Num → Prop) : C.through M ρ i p ↔ C.through M ρ (Chain.child M s T i) p := by
    apply forall_congr'
    intro j
    refine imp_congr_right fun hj => ?_
    rw [Chain.source M s K T hi hn ((ho _ hi).1 hn).2.1 hj]
  cases d <;> apply hx

def stable (Z : M.Str) (d : ℕ) (i : M.Num) :=
  ∀ m, d ≤ m → (C.eval M ρ (m+1) Z i ↔ C.eval M ρ m Z i)

theorem settle (Z : M.Str) (d : ℕ) :
    ∀ i, M.lt i s → C.depth M ρ d i → C.stable M ρ Z (2*d+1) i := by
  induction d with
  | zero =>
    have anchor (i) (hi : M.lt i s) (hd : C.depth M ρ 0 i) (hn : ¬M.bit K i) :
        C.stable M ρ Z 0 i := by
      have hb : ¬M.le b i := (at_source M C ρ hi hn _).mp hd
      exact fun m _ => (input M C ρ _ Z hi hb).trans (input M C ρ _ Z hi hb).symm
    intro i hi hd m hm
    by_cases hb : M.le b i
    · by_cases hn : M.bit K i
      · obtain _ | m := m
        · omega
        rw [inverter M C ρ _ Z hi hb hn,inverter M C ρ _ Z hi hb hn]
        apply toggle_congr
        refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun hu => ?_
        have he := (hd j hj hu).2
        exact (input M C ρ _ Z hj he).trans (input M C ρ _ Z hj he).symm
      exact anchor i hi hd hn m (by omega)
    exact (input M C ρ _ Z hi hb).trans (input M C ρ _ Z hi hb).symm
  | succ d ih =>
    have anchor (i) (hi : M.lt i s) (hn : ¬M.bit K i)
        (h : M.le b i → C.below M ρ i (C.depth M ρ d)) : C.stable M ρ Z (2*(d+1)) i := by
      intro m hm
      by_cases hb : M.le b i
      · obtain _ | m := m
        · omega
        rw [logic M C ρ _ Z hi hb hn,logic M C ρ _ Z hi hb hn,gateValue,gateValue]
        split
        · exact forall_congr' fun j => imp_congr_right fun hj => imp_congr_right fun he =>
            ih _ hj (h hb _ hj he) _ (by omega)
        exact exists_congr fun j => and_congr_right fun hj => and_congr_right fun he =>
          ih _ hj (h hb _ hj he) _ (by omega)
      exact (input M C ρ _ Z hi hb).trans (input M C ρ _ Z hi hb).symm
    intro i hi hd m hm
    by_cases hb : M.le b i
    · by_cases hn : M.bit K i
      · obtain _ | m := m
        · omega
        rw [inverter M C ρ _ Z hi hb hn,inverter M C ρ _ Z hi hb hn]
        apply toggle_congr
        refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun hu => ?_
        exact anchor j hj (hd j hj hu).1 (hd j hj hu).2 m (by omega)
      exact anchor i hi hn ((at_source M C ρ hi hn _).mp hd) m (by omega)
    exact (input M C ρ _ Z hi hb).trans (input M C ρ _ Z hi hb).symm

end Ordered


end FeasibleLowerBounds.Internal.Restriction
