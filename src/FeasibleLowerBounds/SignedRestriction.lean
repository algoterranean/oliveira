module
public import FeasibleLowerBounds.SignedBatch

/-! One retained set and one binary coloring for a whole batch. Every completion hits every live request. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Batch
open Project CleanSigned

def demand (W : LFPNumTerm Γ) (q t : ℕ) := LFPNumTerm.add
  (.add (PolarScan.sizeTerm W q t) (literal q)) .one

def need (w : M.Num) (q t : ℕ) :=
  M.add (M.add (Binary.count M w (2^q) t) (num M q)) M.one

theorem large (w : M.Num) (q t : ℕ) (hq : 1 ≤ q) : M.lt M.one (need M w q t) := by
  apply (M.b11 _ _).mp
  rw [addComm]
  exact M.le_trans (numPos M hq) (M.b8 _ _)

variable (J : Request (.num :: Γ)) (W N B : LFPNumTerm Γ) (A : LFPStrTerm Γ) (q t : ℕ)

def sparseInput : Sparse.Input Γ :=
  ⟨W,B,N,.mul (literal q) (demand W q t),A,footprints J W N⟩

def retain := (sparseInput J W N B A q t).output (q+1)

def paint (Z : LFPStrTerm Γ) := PolarScan.assignment W N (menu J W N (PolarScan.sizeTerm W q t) Z) q t
def coloring := paint J W N q t (retain J W N B A q t)

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ
local notation "n" => N.eval E ρ
local notation "b" => B.eval E ρ
local notation "X" => A.eval E ρ
local notation "r" => num M q
local notation "k" => need M w q t
local notation "U" => LFPStrTerm.eval E (footprints J W N) ρ
local notation "R" => LFPStrTerm.eval E (retain J W N B A q t) ρ
local notation "Y" => LFPStrTerm.eval E (coloring J W N B A q t) ρ
local notation "s" => fun i => J.read M (ScopedEnv.cons i ρ)

theorem demand_eval : (demand W q t).eval E ρ = k := by
  simp only [demand,LFPNumTerm.eval,PolarScan.size_spec,literal_spec,need]

theorem retained (hb : M.le M.one b) (ha : M.le (M.mul b b) (Count.total M X w))
    (h : ∀ i, M.lt i n → (s i).valid w r k)
    (hs : M.lt (M.mul n (pow M (M.mul r k) (q+1))) (pow M b (q+1))) :
    Sparse.SparseSet M w b n X U (q+1) R := by
  rw [retain,Sparse.Input.output_eval]
  exact Sparse.select M hb ha (bounded M J W N ρ h) hs

theorem sparse_hits (hr : Sparse.SparseSet M w b n X U (q+1) R) :
    ∀ i, M.lt i n → M.le (Sparse.overlap M w ((s i).support w) R) r := by
  intro i hi
  have h := hr.2.2.2 _ hi
  rw [footprint_row M J W N ρ hi,Small.succ] at h
  exact (M.b11 _ _).mpr h

theorem paint_spec (Z : LFPStrTerm Γ) (hq : 1 ≤ q) (ht : 0 < t) (hw : M.le M.one w)
    (hn : M.le n (pow M w t)) (h : ∀ i, M.lt i n → (s i).valid w r k)
    (hf : ∀ i, M.lt i n → M.le (Sparse.overlap M w ((s i).support w) (Z.eval E ρ)) r) :
    Palette.total M w (num M 2) ((paint J W N q t Z).eval E ρ) ∧
    ∀ V, extendsOn M w (Z.eval E ρ) ((paint J W N q t Z).eval E ρ) V →
      ∀ i, M.lt i n → (s i).success w V := by
  let P := PolarScan.sizeTerm W q t
  have hp : M.le (M.add (P.eval E ρ) r) k := by
    rw [show P = PolarScan.sizeTerm W q t from rfl,PolarScan.size_spec]; exact M.b8 _ _
  have hm := build M J W N P Z ρ h hp hf
  have hx : P.eval E ρ = Binary.count M w (2^q) t := PolarScan.size_spec M W ρ q t
  rw [hx] at hm
  have hy := PolarScan.binary M w n q _ hq ht hw hn hm
  refine ⟨?_,?_⟩
  · rw [paint,PolarScan.assignment_spec]; exact hy.1
  intro V hv
  refine force M J W N P Z ρ h hp hf ((paint J W N q t Z).eval E ρ) V ?_ hv
  rw [hx,paint,PolarScan.assignment_spec]
  exact hy.2

theorem simultaneous (hq : 1 ≤ q) (ht : 0 < t)
    (hb : M.le M.one b) (ha : M.le (M.mul b b) (Count.total M X w))
    (hn : M.le n (pow M w t))
    (h : ∀ i, M.lt i n → (s i).valid w r k)
    (hs : M.lt (M.mul n (pow M (M.mul r k) (q+1))) (pow M b (q+1))) :
    Sparse.SparseSet M w b n X U (q+1) R ∧ Palette.total M w (num M 2) Y ∧
      ∀ V, extendsOn M w R Y V → ∀ i, M.lt i n → (s i).success w V := by
  have hr := retained M J W N B A q t ρ hb ha h hs
  have hf := sparse_hits M J W N B A q t ρ hr
  exact ⟨hr,paint_spec M J W N q t ρ _ hq ht
    (M.le_trans hb (M.le_trans (mulLower M hb b) (M.le_trans ha (Count.bounded M X w)))) hn h hf⟩

end Batch


end FeasibleLowerBounds.Internal.Restriction
