module
public import FeasibleLowerBounds.SignedMatrix

/-! A single restriction reduces every input DNF to at most q live variables. Completion invariance is for the original DNF. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Joint
open Bundle Link Count
variable (J : Tables Γ) (W G H B : LFPNumTerm Γ) (A : LFPStrTerm Γ) (q t : ℕ)

def selector : Sparse.Input Γ :=
  ⟨W,B,size G H,limit W q t,A,table J W G H q t⟩
def keep := (selector J W G H B A q t).output (q+1)
def paint := Batch.paint (requests J W G H q t) W (.mul G H) q t (keep J W G H B A q t)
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
local notation "b" => B.eval E ρ
local notation "X" => A.eval E ρ
local notation "R" => LFPStrTerm.eval E (keep J W G H B A q t) ρ
local notation "Y" => LFPStrTerm.eval E (paint J W G H B A q t) ρ

theorem bounded (hq : 1 ≤ q) (hv : Bundle.valid M J W G H q ρ) :
    Sparse.GoodTable M w (M.add m g) D U := by
  intro a ha
  rw [Link.width]
  by_cases he : M.le m a
  · have e := Gap.equation M he
    have hi : M.lt (Gap.gap M a m) g := by
      rw [← e] at ha
      exact ⟨cancelLeL M ha.1,fun h' => ha.2 (congrArg (M.add m) h')⟩
    rw [← e,last M J W G H q t ρ hi]
    exact History.final_size M _ _ _ q t hq (hv _ hi).2
  have hi := notLe M he
  rw [first M J W G H q t ρ hi]
  exact M.le_trans (Slot.bound _ _ _ _ (Bundle.slots M J W G H q t ρ hq hv a hi)) (large M W q t ρ hq)

theorem restricted (hq : 1 ≤ q) (ht : 0 < t)
    (hb : M.le M.one b) (ha : M.le (M.mul b b) (total M X w))
    (hn : M.le m (pow M w t)) (hv : Bundle.valid M J W G H q ρ)
    (hs : M.lt (M.mul (M.add m g) (pow M D (q+1))) (pow M b (q+1))) :
    Sparse.SparseSet M w b (M.add m g) X U (q+1) R ∧ Palette.total M w (num M 2) Y ∧
      (∀ i, M.lt i g → M.le (total M (History.localSupport M w (n i) (T i) q t R) w) (num M q)) ∧
      ∀ V, CleanSigned.extendsOn M w R Y V →
        ∀ i, M.lt i g → History.agree M w (n i) (T i) q t V := by
  have hr : Sparse.SparseSet M w b (M.add m g) X U (q+1) R := by
    rw [keep,Sparse.Input.output_eval]
    exact Sparse.select M hb ha (bounded M J W G H q t ρ hq hv) hs
  have hit (a) (ha : M.lt a (M.add m g)) :
      M.le (Sparse.overlap M w (row M U w a) R) (num M q) := by
    apply (M.b11 _ _).mpr
    rw [← Small.succ]
    exact hr.2.2.2 a ha
  have hw := M.le_trans hb (M.le_trans (mulLower M hb b) (M.le_trans ha (Count.bounded M X w)))
  obtain ⟨hy,hf⟩ := Batch.paint_spec M F W (.mul G H) q t ρ (keep J W G H B A q t)
    hq ht hw hn (Bundle.slots M J W G H q t ρ hq hv) (by
      intro a hi
      have e := hit a (ltLe M hi (M.b8 m g))
      rw [first M J W G H q t ρ hi] at e
      exact e)
  refine ⟨hr,hy,?_,fun V he => Bundle.preserve M J W G H q t ρ hq hv V (hf V he)⟩
  intro i hi
  have e := hit _ (addStrictL M m hi)
  rw [last M J W G H q t ρ hi] at e
  exact e

def evaluate (Z : M.Str) (i : M.Num) :=
  SignedReduce.Value.dnf M (Project.lanes M w) (n i) (T i) (Fill.truth M w (Fill.bits M w R Y Z))

theorem depends (hq : 1 ≤ q) (ht : 0 < t)
    (hb : M.le M.one b) (ha : M.le (M.mul b b) (total M X w))
    (hn : M.le m (pow M w t)) (hv : Bundle.valid M J W G H q ρ)
    (hs : M.lt (M.mul (M.add m g) (pow M D (q+1))) (pow M b (q+1)))
    (i : M.Num) (hi : M.lt i g) (Z Z' : M.Str)
    (he : ∀ v, M.bit (History.localSupport M w (n i) (T i) q t R) v → (M.bit Z v ↔ M.bit Z' v)) :
    evaluate M J W G H B A q t ρ Z i ↔ evaluate M J W G H B A q t ρ Z' i := by
  obtain ⟨_,_,_,hf⟩ := restricted M J W G H B A q t ρ hq ht hb ha hn hv hs
  exact (hf _ (Fill.extendsOn M w R Y Z) i hi).symm.trans
    ((History.depends M w (n i) (T i) q t R Y Z Z' he).trans
      (hf _ (Fill.extendsOn M w R Y Z') i hi))

end Joint


end FeasibleLowerBounds.Internal.Restriction
