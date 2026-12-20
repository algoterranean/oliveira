module
public import FeasibleLowerBounds.OliveiraNumbering

/-! Encode both local sources and earlier gate references of an ordinary binary circuit. Decode the two ports and operation at every gate. -/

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
open Link
def bit (T : ℕ) (i : Fin s) := Signal.on Std (row Std T Std.one i.val)
theorem port {h r G : ℕ} (p : ℕ → Pin n s) (hr : r < h) (hs : r ≤ s)
    (he : earlier r (p r)) (hg : Graph.simple Std n G) (T : ℕ) :
    Signal.on Std (Wire.port Std s Std.one (links h s p)
      (Source.bits Std n (source n h p) G h) T r) ↔
      FeasibleLowerBounds.Wire.value (adj n G) (bit T) (p r) := by
  have hl := lookup p hr hs he
  by_cases hy : prior h s p r r < r
  · obtain ⟨i,hi⟩ := hl.1.mp hy
    have e : Wire.index Std s (links h s p) r = i.val := hl.2 i hi
    erw [Wire.earlier _ _ _ _ _ _ _ ((std_lt ..).mpr hy),e,hi]
    rfl
  have hm := mt hl.1.mpr hy
  erw [Wire.external _ _ _ _ _ _ _ (mt (std_lt ..).mp hy),
    Source.bits_at _ _ _ _ _ _ ((std_lt ..).mpr hr),external p hr]
  cases hx : p r with
  | gate k => exact (hm ⟨k,hx⟩).elim
  | zero | one => simp [localBit,active,points,FeasibleLowerBounds.Wire.value]
  | edge i j e =>
    exact (and_iff_right (show active (FeasibleLowerBounds.Wire.edge (s := s) i j e) from trivial)).trans
      (edge_test e (simple hg))

variable (C : FeasibleLowerBounds.Circuit n s)
def lines := list C.net (Nat.le_refl s)
def first (r : ℕ) :=
  if r = s then wire (Nat.le_refl s) C.out else (lines C r).x
def second (r : ℕ) := (lines C r).y
def board : Board Std :=
  ⟨⟨s,mask s (fun i => (lines C i).op = .meet),links (s+1) s (first C),links s s (second C)⟩,
    source n (s+1) (first C),source n s (second C)⟩

theorem valid : (board C).valid n := by
  constructor
  · intro i hi
    exact source_valid (h := s+1) (first C) (Nat.lt_succ_of_le hi)
  exact fun _ hi => source_valid (h := s) (second C) ((std_lt ..).mp hi)

def X (G : ℕ) := Source.bits Std n (board C).left G (s+1)
def Y (G : ℕ) := Source.bits Std n (board C).right G s
def bits (G : ℕ) := Signal.run Std (board C).D (X C G) (Y C G)

theorem row_equation {G : ℕ} (hg : Graph.simple Std n G) (i : Fin s) :
    bit (bits C G) i ↔ (lines C i.val).run (adj n G) (bit (bits C G)) := by
  obtain ⟨hx,hy⟩ := legal C.net (Nat.le_refl s) _ i.isLt
  have ef : first C i.val = (lines C i.val).x := ite_eq_right (Nat.ne_of_lt i.isLt)
  have ex := port (first C) (Nat.lt_succ_of_lt i.isLt) i.isLt.le (ef.symm ▸ hx) hg (bits C G)
  rw [ef] at ex
  have ey := port (second C) i.isLt i.isLt.le hy hg (bits C G)
  have f : Std.bit (board C).D.tag i.val ↔ (lines C i.val).op = .meet :=
    member (fun j => (lines C j).op = .meet) i.isLt
  refine (Signal.equation Std (board C).D (X C G) (Y C G) ((std_lt ..).mpr i.isLt)).trans ?_
  unfold Line.run
  cases e : (lines C i.val).op with
  | meet =>
    erw [Net.op_and _ _ (f.mpr e)]
    exact and_congr ex ey
  | join =>
    erw [Net.op_or _ _ (fun h => by have := f.mp h; rw [e] at this; contradiction)]
    exact or_congr ex ey

end Chrono

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
