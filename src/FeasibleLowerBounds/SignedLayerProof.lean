module
public import FeasibleLowerBounds.SignedLayer

/-! A simultaneous restriction lemma in first-order PV₁. Each raw DNF evaluates identically after zeroing completion bits outside its computed small support. -/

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
open Weighted.Data (shift shift_matches)

def live (W N : LFPNumTerm Γ) (T R : LFPStrTerm Γ) (q t : ℕ) :=
  Count.combine true W (History.finalTerm W N T q t) R

def value (W N : LFPNumTerm Γ) (T R Y Z : LFPStrTerm Γ) :=
  SignedReduce.Value.test (Project.laneTerm W) N T (Fill.literals W (Fill.term W R Y Z))

def reduced (W N : LFPNumTerm Γ) (T R Y Z : LFPStrTerm Γ) (q t : ℕ) : OpenFormula Γ :=
  let F := live W N T R q t
  let E := value W N T R Y
  .and (.leNum (Count.term F W) (literal q)) (Flip.eqv (E Z) (E (Count.combine true W Z F)))

def cells (Z : LFPStrTerm Γ) : OpenFormula Γ :=
  .not (Matrix.someBelow G (.not (reduced (shift.natT W) J.height J.table
    (shift.strT (keep J W G H B A q t)) (shift.strT (paint J W G H B A q t)) (shift.strT Z) q t)))

def premise : OpenFormula Γ :=
  .and (.leNum .one B) (.and (.leNum (.mul B B) (Count.term A W))
    (.and (.leNum (.mul G H) (powTerm W t)) (.and (good J W G H q t)
      (.leNum (.add (.mul (size G H) (powTerm (limit W q t) (q+1))) .one) (powTerm B (q+1))))))

def selected : OpenFormula Γ :=
  (Sparse.args W B (size G H) B A (table J W G H q t) (keep J W G H B A q t)).propT
    (Sparse.result (q+1))

def claim (Z : LFPStrTerm Γ) : OpenFormula Γ :=
  .imp (premise J W G H B A q t) (.and (selected J W G H B A q t) (cells J W G H B A q t Z))

section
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

theorem live_spec (N : LFPNumTerm Γ) (T' R' : LFPStrTerm Γ) :
    (live W N T' R' q t).eval E ρ =
      History.localSupport M w (N.eval E ρ) (T'.eval E ρ) q t (R'.eval E ρ) := by
  rw [live,combine_spec,History.final_spec]; rfl

theorem value_iff (N : LFPNumTerm Γ) (T' R' Y' Z : LFPStrTerm Γ) :
    (value W N T' R' Y' Z).Realize E ρ ↔ SignedReduce.Value.dnf M (Project.lanes M w)
      (N.eval E ρ) (T'.eval E ρ) (Fill.truth M w
        (Fill.bits M w (R'.eval E ρ) (Y'.eval E ρ) (Z.eval E ρ))) := by
  rw [value,SignedReduce.Value.test_iff,Fill.literals_spec,Fill.term_spec,
    Project.laneTerm,LFPNumTerm.eval,literal_spec]; rfl

theorem selected_iff : (selected J W G H B A q t).Realize E ρ ↔
    Sparse.SparseSet M w b (M.add m g) X U (q+1) R := by
  have e := (((((((Sub.empty_match M ρ).pushS (table J W G H q t)).pushS A).pushN
    (size G H)).pushN B).pushN W).pushS (keep J W G H B A q t)).pushN B
  rw [selected,Sparse.args,Sparse.params,e.realize]
  exact Sparse.result_iff M _ _ _ _ _ _ _

theorem premise_iff : (premise J W G H B A q t).Realize E ρ ↔
    M.le M.one b ∧ M.le (M.mul b b) (total M X w) ∧ M.le m (pow M w t) ∧
    Bundle.valid M J W G H q ρ ∧
    M.lt (M.mul (M.add m g) (pow M D (q+1))) (pow M b (q+1)) := by
  simp only [premise,size,OpenFormula.Realize,LFPNumTerm.eval,Count.term_spec,powTerm_spec,
    limit_spec,good_iff,succ_le]

theorem correct (Z : LFPStrTerm Γ) (hq : 1 ≤ q) (ht : 0 < t) :
    (claim J W G H B A q t Z).Realize E ρ := by
  intro h'
  obtain ⟨hb,ha,hn,hv,hs⟩ := (premise_iff M J W G H B A q t ρ).mp h'
  obtain ⟨hr,_,hl,_⟩ := restricted M J W G H B A q t ρ hq ht hb ha hn hv hs
  refine ⟨(selected_iff M J W G H B A q t ρ).mpr hr,?_⟩
  rw [cells,OpenFormula.Realize,Matrix.someBelow_iff]
  simp only [not_exists,not_and]
  intro i hi
  have e := shift_matches M ρ i
  simp only [OpenFormula.Realize,not_not,reduced,Count.term_spec,literal_spec,live_spec,
    Flip.eqv_iff,value_iff,combine_spec,e.evalS,e.evalN]
  refine ⟨hl _ hi,depends M J W G H B A q t ρ hq ht hb ha hn hv hs i hi (Z.eval E ρ)
    (inter M w (Z.eval E ρ) (History.localSupport M w (n i) (T i) q t R)) ?_⟩
  intro v hx
  exact ⟨fun hz => (and_iff ..).mpr ⟨((and_iff ..).mp hx).1,hz,hx⟩,fun hz => ((and_iff ..).mp hz).2.1⟩

end
open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem derive (Z : LFPStrTerm Γ) (hΓ : ∀ s ∈ Γ, s = Sort2.str) (hq : 1 ≤ q) (ht : 0 < t) :
    Proves PV₁ (sentence (claim J W G H B A q t Z)) :=
  (lift_proof hΓ (Ground.complete (fun D ξ => correct D J W G H B A q t ξ Z hq ht))).mono fragment_subset

def formula (q t : ℕ) : OpenFormula Markers :=
  let w := LFPNumTerm.len (Γ := Markers) (.svar .here)
  let g := LFPNumTerm.len (Γ := Markers) (.svar (.there .here))
  let h := LFPNumTerm.len (Γ := Markers) (.svar (.there (.there .here)))
  let b := LFPNumTerm.len (Γ := Markers) (.svar (.there (.there (.there .here))))
  let a := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there .here))))
  let l := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there (.there .here)))))
  let x := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there (.there (.there .here))))))
  let z := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there (.there (.there (.there .here)))))))
  claim (packed w h l x) w g h b a q t z

theorem proof (hq : 1 ≤ q) (ht : 0 < t) : Proves PV₁ (sentence (formula q t)) :=
  derive _ _ _ _ _ _ q t _ (by simp [Markers]) hq ht

end Joint


end FeasibleLowerBounds.Internal.Restriction
