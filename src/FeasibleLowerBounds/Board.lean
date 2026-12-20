module
public import FeasibleLowerBounds.Graph

/-! Actual circuit semantics and the graph-independent family sweep on a common two-sorted circuit description. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Source
open Link Simulation Observe

variable (M : VPVModel.{u}) (w C r P : M.Num) (q : ℕ) (X : ListIn M) (H i : M.Num)
  (hp : Bank.Params M C r P q) (hi : M.lt i H) (hx : valid M w X i)
include hp hi hx

theorem good : Bank.good M w C r P q (row M (bank M w C X H) (Reduce.cap M w C) i) := by
  rw [bank_at M w C r P q X H i hp hi hx]
  exact (record_saved M w C r P q X i hp hx).valid

theorem forward (K : M.Str) :
    Compare.relate M w C true (included M w K)
      (row M (bits M w X (Graph.plant M w K) H) M.one i)
      (row M (bank M w C X H) (Reduce.cap M w C) i) := by
  intro h
  obtain ⟨hm,hg⟩ := (bits_at M w X _ H i hi).mp h
  exact (view_at M w C r P q X H i hp hi hx _).mpr
    ⟨hm,Graph.subset M w K (not_singleton M w (hx hm)) hg⟩

theorem backward (G : M.Str) :
    Compare.relate M w C false (clique M w G)
      (row M (bits M w X G H) M.one i) (row M (bank M w C X H) (Reduce.cap M w C) i) :=
  fun h => (bits_at M w X G H i hi).mpr ((view_at M w C r P q X H i hp hi hx _).mp h)

end Source

structure Board (M : VPVModel.{u}) where
  D : Net M
  left : Source.ListIn M
  right : Source.ListIn M

namespace Board
open Simulation Observe
variable {M : VPVModel.{u}} (J : Board M) (w C r P : M.Num) (q : ℕ)

def valid :=
  (∀ i, M.le i J.D.H → Source.valid M w J.left i) ∧
  (∀ i, M.lt i J.D.H → Source.valid M w J.right i)

def yes (G : M.Str) := Signal.accept M J.D
  (Source.bits M w J.left G (M.add J.D.H M.one)) (Source.bits M w J.right G J.D.H)

def error (k : ℕ) (G : M.Str) :=
  Graph.simple M w G ∧ ¬(J.yes w G ↔ Graph.has M w G k)

def first := Source.bank M w C J.left (M.add J.D.H M.one)
def second := Source.bank M w C J.right J.D.H
local notation "X" => J.first w C
local notation "Y" => J.second w C

def output := GateScan.out M w C r P q J.D X Y
def empty := Reduce.h M w C (J.output w C r P q) = M.zero
def choice (b : M.Num) := GateScan.pick M w C r P q J.D X Y b
def miss (b : M.Num) := Graph.plant M w (J.choice w C r P q b)
def requests (G : M.Str) := GateScan.requests M w C r P q J.D X Y G

variable (hp : Bank.Params M C r P q) (hv : J.valid w)
include hp hv

theorem sources : GateScan.sources M w C r P q J.D X Y :=
  ⟨fun i hi => Source.good M w C r P q J.left _ i hp ((M.b11 _ _).mp hi) (hv.1 i hi),
   fun i hi => Source.good M w C r P q J.right _ i hp hi (hv.2 i hi)⟩

theorem output_good : Bank.good M w C r P q (J.output w C r P q) :=
  GateScan.output_good M w C r P q J.D X Y hp (J.sources w C r P q hp hv)

theorem positive (b : M.Num) (hw : M.le (Catalogue.span M b (q+1)) w)
    (hsmall : M.lt (M.mul J.D.H (Batch.charge M r P q)) (Descent.pow M b (q+1)))
    (hempty : J.empty w C r P q) :
    J.error w (q+1) (J.miss w C r P q b) := by
  let K := J.choice w C r P q b
  have hs := J.sources w C r P q hp hv
  obtain ⟨hl,he,hsafe⟩ := GateScan.positive M w C r P q J.D X Y hp hs b hw hsmall
  refine ⟨Graph.simple_plant M w K,fun h => ?_⟩
  have hyes := h.mpr (Graph.has_plant M w K (q+1) hl he)
  have ht := GateScan.forward M w C r P q J.D X Y hp hs K _ _
    ⟨fun i hi => Source.forward M w C r P q J.left _ i hp ((M.b11 _ _).mp hi) (hv.1 i hi) K,
     fun i hi => Source.forward M w C r P q J.right _ i hp hi (hv.2 i hi) K⟩ hsafe hyes
  obtain ⟨j,hj,_⟩ := ht
  change M.lt j (Reduce.h M w C (J.output w C r P q)) at hj
  rw [show Reduce.h M w C (J.output w C r P q) = M.zero from hempty] at hj
  exact ltZero _ _ hj

theorem negative (G : M.Str) (hg : Graph.simple M w G) (hn : ¬ Graph.has M w G (q+1))
    (hr : J.requests w C r P q G) (hout : view M w C (clique M w G) (J.output w C r P q)) :
    J.error w (q+1) G := by
  refine ⟨hg,fun h => hn (h.mp ?_)⟩
  exact GateScan.backward M w C r P q J.D X Y hp (J.sources w C r P q hp hv) G _ _
    ⟨fun i hi => Source.backward M w C r P q J.left _ i hp ((M.b11 _ _).mp hi) (hv.1 i hi) G,
     fun i hi => Source.backward M w C r P q J.right _ i hp hi (hv.2 i hi) G⟩ hr hout

end Board

end Internal
end FeasibleLowerBounds
