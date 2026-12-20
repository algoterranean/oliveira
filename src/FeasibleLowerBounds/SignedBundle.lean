module
public import FeasibleLowerBounds.SignedHistory

/-! Flatten gate and step indices. The same two output terms preserve all the supplied histories on every completion. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Bundle
open Weighted.Data (shift shift_matches)
open Digit _root_.FeasibleLowerBounds.Internal.Restriction.History

structure Tables (Γ : List Sort2) where
  height : LFPNumTerm (.num :: Γ)
  table : LFPStrTerm (.num :: Γ)

variable (J : Tables Γ) (W G H B : LFPNumTerm Γ) (A : LFPStrTerm Γ) (q t : ℕ)

def requests : Request (.num :: Γ) :=
  let g := shift.natT G
  let h := shift.natT H
  let σ := Batch.slotAt (divTerm g h (.var .here))
  History.request (shift.natT W) (σ.natT J.height) (σ.strT J.table) q t (remTerm g h (.var .here))

def supports := Batch.footprints (requests J W G H q t) W (.mul G H)
def retained := Batch.retain (requests J W G H q t) W (.mul G H) B A q t
def colors := Batch.coloring (requests J W G H q t) W (.mul G H) B A q t

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ
local notation "g" => G.eval E ρ
local notation "h" => H.eval E ρ
local notation "b" => B.eval E ρ
local notation "X" => A.eval E ρ
local notation "k" => Batch.need M w q t
local notation "U" => LFPStrTerm.eval E (supports J W G H q t) ρ
local notation "R" => LFPStrTerm.eval E (retained J W G H B A q t) ρ
local notation "Y" => LFPStrTerm.eval E (colors J W G H B A q t) ρ
local notation "η" => fun i => (ScopedEnv.cons i ρ : Context M (Sort2.num :: Γ))
local notation "n" => fun i => J.height.eval E (η i)
local notation "T" => fun i => J.table.eval E (η i)
local notation "F" => requests J W G H q t

theorem read (a : M.Num) : Request.read M F (η a) =
    History.slot M w (n (div M g h a)) (T (div M g h a)) q t (rem M g h a) := by
  have e := shift_matches M ρ a
  have hd := e.pushN (divTerm (shift.natT G) (shift.natT H) (.var .here))
  rw [requests,History.request_spec,Batch.slotAt,hd.evalN,hd.evalS]
  simp only [div_spec,rem_spec,e.evalN]
  rfl

def valid := ∀ i, M.lt i g → M.le (n i) h ∧ History.valid M w (n i) (T i) q

theorem slots (hq : 1 ≤ q) (hv : valid M J W G H q ρ) :
    ∀ a, M.lt a (M.mul g h) → (Request.read M F (η a)).valid w (num M q) k := by
  intro a ha
  rw [read]
  exact slot_valid M w _ _ q t hq (hv _ (Digit.split M g h a ha).1).2 _

theorem preserve (hq : 1 ≤ q) (hv : valid M J W G H q ρ) (V : M.Str)
    (hf : ∀ a, M.lt a (M.mul g h) → (Request.read M F (η a)).success w V)
    (i : M.Num) (hi : M.lt i g) : agree M w (n i) (T i) q t V := by
  apply History.exact M w _ _ q t hq (hv i hi).2 V
  intro j hj
  have hj' := ltLe M hj (hv i hi).1
  have hx := hf _ (Raw.address M hi hj')
  obtain ⟨hd,hm⟩ := Digit.decode M g h hi hj'
  dsimp only at hx
  rw [read,hd,hm] at hx
  exact hx

theorem simultaneous (hq : 1 ≤ q) (ht : 0 < t)
    (hb : M.le M.one b) (ha : M.le (M.mul b b) (Count.total M X w))
    (hn : M.le (M.mul g h) (pow M w t)) (hv : valid M J W G H q ρ)
    (hs : M.lt (M.mul (M.mul g h) (pow M (M.mul (num M q) k) (q+1))) (pow M b (q+1))) :
    Sparse.SparseSet M w b (M.mul g h) X U (q+1) R ∧ Palette.total M w (num M 2) Y ∧
      ∀ V, CleanSigned.extendsOn M w R Y V →
        ∀ i, M.lt i g → agree M w (n i) (T i) q t V := by
  obtain ⟨hr,hy,hf⟩ := Batch.simultaneous M F W (.mul G H) B A q t ρ hq ht hb ha hn
    (slots M J W G H q t ρ hq hv) hs
  refine ⟨hr,hy,?_⟩
  intro V he i hi
  exact preserve M J W G H q t ρ hq hv V (hf V he) i hi

end Bundle


end FeasibleLowerBounds.Internal.Restriction
