module
public import FeasibleLowerBounds.SignedSupport

/-! Append one last-family support per gate after the rectangular compression histories. Both portions fit the final-family bound. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Joint
open Bundle
open Weighted.Data (shift shift_matches)
open Link Count
variable (J : Tables Γ) (W G H : LFPNumTerm Γ) (q t : ℕ)

def limit (W : LFPNumTerm Γ) (q t : ℕ) : LFPNumTerm Γ :=
  let p := Batch.demand W q t
  let r := literal q (Γ := Γ)
  .mul r (.mul (literal (q+1)) (powTerm (.mul (.mul (literal 2) r) p) q))

def size (G H : LFPNumTerm Γ) := LFPNumTerm.add (.mul G H) G

def fetch : LFPStrTerm (.num :: Γ) :=
  let d := shift.natT (.mul G H)
  let σ := Batch.slotAt (Gap.term (.var .here) d)
  Branch.cond (.leNum d (.var .here))
    (History.finalTerm (shift.natT W) (σ.natT J.height) (σ.strT J.table) q t)
    ((requests J W G H q t).support (shift.natT W))

def table := Tabulate.term (fetch J W G H q t) W (size G H)

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ
local notation "g" => G.eval E ρ
local notation "h" => H.eval E ρ
local notation "m" => M.mul g h
local notation "k" => Batch.need M w q t
local notation "U" => LFPStrTerm.eval E (table J W G H q t) ρ
local notation "η" => fun i => (ScopedEnv.cons i ρ : Context M (Sort2.num :: Γ))
local notation "n" => fun i => J.height.eval E (η i)
local notation "T" => fun i => J.table.eval E (η i)
local notation "F" => requests J W G H q t
local notation "D" => History.maxSize M w q t

theorem limit_spec : (limit W q t).eval E ρ = D := by
  simp only [limit,LFPNumTerm.eval,literal_spec,powTerm_spec,Batch.demand_eval,History.maxSize]

theorem large (hq : 1 ≤ q) : M.le (M.mul (num M q) k) D := by
  have hr := M.le_trans (numPos M hq) (mulLower M (numPos M (show 1 ≤ 2 by decide)) (num M q))
  have hp := M.le_trans (Batch.large M w q t hq).1 (mulLower M hr k)
  apply mulMonoL
  refine M.le_trans ?_ (mulLower M (numPos M (show 1 ≤ q+1 by omega)) _)
  have e := pow_mono M hp hq
  rw [pow,pow,mulComm,mulOne] at e
  exact M.le_trans (mulLower M hr k) e

theorem first {a : M.Num} (ha : M.lt a m) :
    row M U w a = (Request.read M F (η a)).support w := by
  let d := shift.natT (LFPNumTerm.mul G H)
  have he : ¬(OpenFormula.leNum d (.var .here)).Realize E (η a) := by
    rw [OpenFormula.Realize,show d = shift.natT (.mul G H) from rfl,(shift_matches M ρ a).evalN]
    exact Sparse.lt_not_le M ha
  have hx : (fetch J W G H q t).eval E (η a) = (Request.read M F (η a)).support w := by
    rw [fetch,Branch.cond_no M _ _ _ _ he,Request.support_spec,(shift_matches M ρ a).evalN]
  rw [table,Tabulate.term_spec]
  refine (Tabulate.atRow _ M _ _ _ (ltLe M ha (M.b8 m g)) ?_).trans hx
  rw [hx]
  exact Slot.short ..

theorem last {i : M.Num} (hi : M.lt i g) :
    row M U w (M.add m i) = History.finalSupport M w (n i) (T i) q t := by
  let a := M.add m i
  let d := shift.natT (LFPNumTerm.mul G H)
  have e := shift_matches M ρ a
  have he : (OpenFormula.leNum d (.var .here)).Realize E (η a) := by
    rw [OpenFormula.Realize,show d = shift.natT (.mul G H) from rfl,e.evalN]; exact M.b8 m i
  have hd := e.pushN (Gap.term (.var .here) d)
  have hx : (fetch J W G H q t).eval E (η a) = History.finalSupport M w (n i) (T i) q t := by
    rw [fetch,Branch.cond_yes M _ _ _ _ he,History.final_spec,Batch.slotAt,hd.evalN,hd.evalS,
      e.evalN,Gap.term_spec,show d = shift.natT (.mul G H) from rfl,e.evalN]
    have eg : Gap.gap M a m = i := addCancelL M (Gap.equation M (M.b8 m i))
    exact congrArg (fun j => History.finalSupport M w (n j) (T j) q t) eg
  rw [table,Tabulate.term_spec]
  refine (Tabulate.atRow _ M _ _ _ (addStrictL M m hi) ?_).trans hx
  rw [hx]
  exact M.compStr_len_le _ _ _

end Joint


end FeasibleLowerBounds.Internal.Restriction
