module
public import FeasibleLowerBounds.OliveiraSlots

/-! An ordinary DAG with a finite set of wires at every gate and an arbitrary output wire. Encoding charges exactly the original s gates, plus a separate output row. -/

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

structure DAG (n s : ℕ) where
  row : Fin s → Row n s
  out : Pin n s
  ordered : ∀ i, (row i).legal i.val

namespace DAG
variable (C : DAG n s)
def levels (r : ℕ) : Row n s :=
  if h : r < s then C.row ⟨r,h⟩ else ⟨false,{C.out}⟩

theorem valid_level (r : ℕ) : (C.levels r).legal r := by
  unfold levels
  split
  · exact C.ordered _
  rename_i h
  intro p _ k hk
  obtain ⟨i,_,rfl⟩ := hk
  omega

def operand (e : ℕ) :=
  (C.levels (e/(slots n s+1))).select (e%(slots n s+1))

def volume (n s : ℕ) := (s+1)*(slots n s+1)

def pack : Wide.Circuit Std :=
  ⟨s,slots n s,mask (s+1) (fun i => (C.levels i).all = true),
    links (volume n s) (s+1) C.operand,source n (volume n s) C.operand⟩

theorem position (r j : ℕ) : C.pack.pos r j = r*(slots n s+1)+j := rfl
theorem decode (r j : ℕ) (hj : j < slots n s+1) :
    C.operand (C.pack.pos r j) = (C.levels r).select j := by
  erw [position,operand,Nat.mul_comm r,Nat.mul_add_div (by omega),Nat.mul_add_mod,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.add_zero]

theorem valid : C.pack.valid n := by
  intro u hu
  exact source_valid (h := volume n s) C.operand ((std_lt ..).mp hu)

theorem admissible {ℓ : ℕ} (h : s ≤ n^ℓ) : Wide.admissible C.pack n ℓ := by
  refine ⟨?_,?_,C.valid⟩
  · erw [TermTime.Bridge.power n]; exact h
  unfold Wide.limit
  erw [TermTime.Bridge.literal]
  exact reflN Std _

theorem pin_value {G : ℕ} (hg : Graph.simple Std n G) (f : Std.Num → Prop)
    {r j : ℕ} (hr : r < s+1) (hj : j < slots n s+1) :
    C.pack.value n G f r j ↔ FeasibleLowerBounds.Wire.value (adj n G) (fun i => f i.val)
      ((C.levels r).select j) := by
  let u : ℕ := C.pack.pos r j
  have hu : u < volume n s := (std_lt ..).mp
    (C.pack.pos_lt ((std_lt ..).mpr hr) ((std_lt ..).mpr hj))
  have he : earlier r (C.operand u) := by
    rw [show C.operand u = _ from C.decode r j hj]
    exact Row.legal_select _ (C.valid_level r) j
  have hl := lookup C.operand hu hr.le he
  have eq : C.pack.ref r j = prior (volume n s) (s+1) C.operand u r := rfl
  rw [← C.decode r j hj]
  unfold Wide.Circuit.value
  split
  · rename_i h
    obtain ⟨i,hi⟩ := hl.1.mp ((std_lt ..).mp h)
    erw [eq,hl.2 i hi,hi]
    rfl
  rename_i h
  have hm : ¬∃ i, C.operand u = .gate i := fun hp => h ((std_lt ..).mpr (hl.1.mpr hp))
  apply (external C.operand hu G).trans
  change localBit G (C.operand u) ↔ FeasibleLowerBounds.Wire.value _ _ (C.operand u)
  cases hx : C.operand u with
  | gate k => exact (hm ⟨k,hx⟩).elim
  | zero | one => simp [localBit,active,points,FeasibleLowerBounds.Wire.value]
  | edge i j e =>
    exact (and_iff_right (show active (FeasibleLowerBounds.Wire.edge (s := s) i j e) from trivial)).trans
      (edge_test e (simple hg))

theorem level_value {G : ℕ} (hg : Graph.simple Std n G) (f : Std.Num → Prop) {r : ℕ}
    (hr : r < s+1) : C.pack.gate n G f r ↔
      (C.levels r).eval (adj n G) (fun i => f i.val) := by
  have e : Std.bit C.pack.flags r ↔ (C.levels r).all = true :=
    member (fun i => (C.levels i).all = true) hr
  unfold Wide.Circuit.gate
  apply Iff.trans _ ((C.levels r).select_iff (adj n G) (fun i => f i.val))
  by_cases h : Std.bit C.pack.flags r
  · rw [ite_eq_left h,ite_eq_left (e.mp h)]
    exact forall_congr' fun j => (imp_congr (std_lt ..) Iff.rfl).trans
      (imp_congr_right (fun h => C.pin_value hg f hr h))
  rw [ite_eq_right h,ite_eq_right (fun p => h (e.mpr p))]
  exact exists_congr fun j => (and_congr (std_lt ..) Iff.rfl).trans
    (and_congr_right (fun h => C.pin_value hg f hr h))

end DAG

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
