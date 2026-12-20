module
public import FeasibleLowerBounds.WidePorts

/-! The generated binary ports implement a neutral initial value, the preceding partial result, and the referenced operand. All table lookups use the internal counters. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Wide
open Link
variable {M : VPVModel.{0}}

theorem connected (M : VPVModel.{0}) (h : M.Num) (a x z : M.Str) (u : M.Num)
    {v : M.Num} (hv : M.lt v u)
    (e : ∀ k, M.lt k u → (M.bit (row M a h u) k ↔ k = v)) :
    Wire.port M h M.one a x z u = row M z M.one v := by
  have hp := (Count.positive_iff M (row M a h u) u).mp
    (Count.positive_of_hit M hv ((e v hv).mpr rfl))
  have he : Wire.index M h a u = v := (e _ hp).mp (Count.first_hit M hp)
  exact (Wire.earlier M _ _ _ _ _ _ hp).trans (congrArg (row M z M.one) he)

theorem external (M : VPVModel.{0}) (h : M.Num) (a x z : M.Str) (u : M.Num)
    (e : ∀ k, M.lt k u → ¬M.bit (row M a h u) k) :
    Wire.port M h M.one a x z u = row M x M.one u :=
  Wire.external M _ _ _ _ _ _ (fun hp => e _ hp (Count.first_hit M hp))

theorem next_inj (M : VPVModel.{0}) (u v : M.Num) :
    M.add u M.one = M.add v M.one ↔ u = v :=
  ⟨fun h => addCancelL M (a := M.one) (by rw [addComm M M.one,addComm M M.one,h]),
    fun e => congrArg (fun i => M.add i M.one) e⟩

variable (D : Circuit M)
local notation "H" => Circuit.height D
local notation "J" => expand D
local notation "E" => M.toLFPInterp
local notation "η" => data D
variable (n : M.Num) (G : M.Str)
local notation "X" => Source.bits M n (Board.left (expand D)) G (M.add (Circuit.height D) M.one)
local notation "Y" => Source.bits M n (Circuit.sources D) G (Circuit.height D)
local notation "V" => Net.mk (Circuit.height D) (Net.tag (Board.D (expand D))) (Net.L (Board.D (expand D))) (Net.R (Board.D (expand D)))

def signals := Signal.run M V X Y
def result (r : M.Num) := M.bit (signals D n G) (D.tail r)

theorem bit_gate (u : M.Num) : Signal.gate M V X Y u ↔ M.bit (signals D n G) u := by
  rw [Signal.gate,Signal.on,entry,coord,mulOne,M.b3,and_iff_right (Signal.zero_lt M)]
  rfl

theorem output : (J).yes n G ↔ result D n G D.last := by
  apply Iff.trans _ (bit_gate D n G (D.tail D.last))
  have hv : M.lt (D.tail D.last) H := (succ_le M).mp (D.finish ▸ reflN M _)
  have he := connected M H (J).D.L X (signals D n G) H hv (fun k hk => by
    rw [left_at D (reflN M _) hk,and_iff_left (Or.inl rfl)]
    exact (iff_of_eq (congrArg (M.add k M.one = ·) D.finish.symm)).trans (next_inj M _ _))
  exact iff_of_eq (congrArg (Signal.on M) he)

variable {r k : M.Num}
theorem start (hr : M.lt r D.rows) :
    Signal.lhs M V X Y (D.pos r M.zero) ↔ M.bit D.flags r := by
  have hz := leLt M (M.b9 D.endSlot) (succN M _)
  have hu := D.pos_lt hr hz
  have he := external M H (J).D.L X (signals D n G) (D.pos r M.zero) (fun v hv => by
    rw [left_at D hu.1 hv,(D.decode hr hz).2]
    simp [hu.2])
  apply (iff_of_eq (congrArg (Signal.on M) he)).trans
  exact (Source.bits_at M n (J).left G _ _ (ltLe M hu (succN M _).1)).trans
    ((and_iff_left (neutral D n G _)).trans (tag_at D hr hz))

theorem step (hr : M.lt r D.rows) (hk : M.lt (M.add k M.one) D.span) :
    Signal.lhs M V X Y (D.pos r (M.add k M.one)) ↔ M.bit (signals D n G) (D.pos r k) := by
  have hu := D.pos_lt hr hk
  have hv : M.lt (D.pos r k) (D.pos r (M.add k M.one)) := by rw [D.next]; exact succN _ _
  have he := connected M H (J).D.L X (signals D n G) _ hv (fun v hv => by
    rw [left_at D hu.1 hv,(D.decode hr hk).2,D.next,and_iff_left (Or.inr (M.b1 k)),next_inj])
  exact (iff_of_eq (congrArg (Signal.on M) he)).trans (bit_gate D n G _)

theorem operand (hr : M.lt r D.rows) (hk : M.lt k D.span) :
    Signal.rhs M V X Y (D.pos r k) ↔ D.value n G (result D n G) r k := by
  unfold Circuit.value
  split
  · rename_i hp
    have he := connected M H (J).D.R Y (signals D n G) _ (D.before (j := k) hp)
      (fun v hv => (right_at D hr hk hv).trans (and_iff_right hp))
    exact (iff_of_eq (congrArg (Signal.on M) he)).trans (bit_gate D n G _)
  rename_i hp
  have he := external M H (J).D.R Y (signals D n G) (D.pos r k)
    (fun v hv h => hp ((right_at D hr hk hv).mp h).1)
  exact (iff_of_eq (congrArg (Signal.on M) he)).trans
    (Source.bits_at M n D.sources G H _ (D.pos_lt hr hk))

end Wide

end FeasibleLowerBounds.Internal.Oliveira
