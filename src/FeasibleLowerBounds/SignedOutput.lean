module
public import FeasibleLowerBounds.SignedLocal

/-! A designated DNF in a packed family disagrees with the modular target on the computed assignment. Only arithmetic size and syntactic table hypotheses are needed. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace SignedOutput
open Bundle Weighted.Data
def test (W N : LFPNumTerm Γ) (T : LFPStrTerm Γ) : OpenFormula (.str :: Γ) :=
  let σ : Sub Γ (.str :: Γ) := Sub.lift (fun i => .there i)
  SignedReduce.Value.test (Project.laneTerm (σ.natT W)) (σ.natT N) (σ.strT T)
    (Fill.literals (σ.natT W) (.svar .here))

theorem test_iff (W N : LFPNumTerm Γ) (T : LFPStrTerm Γ) (ρ : Context M Γ) (Z : M.Str) :
    (test W N T).Realize M.toLFPInterp (ScopedEnv.cons Z ρ) ↔
    SignedReduce.Value.dnf M (Project.lanes M (W.eval M.toLFPInterp ρ)) (N.eval M.toLFPInterp ρ)
      (T.eval M.toLFPInterp ρ) (Fill.truth M (W.eval M.toLFPInterp ρ) Z) := by
  have h : (Sub.lift (fun i => .there i) : Sub Γ (.str :: Γ)).Matches M.toLFPInterp
      (ScopedEnv.cons Z ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [test,SignedReduce.Value.test_iff,Fill.literals_spec,Project.laneTerm,
    LFPNumTerm.eval,literal_spec,h.evalS,h.evalN]
  rfl

variable (J : Tables Γ) (W G H B : LFPNumTerm Γ) (A : LFPStrTerm Γ) (I : LFPNumTerm Γ)
  (q t d : ℕ) (invert : Bool)

def task : Flip.Task Γ :=
  let σ := Sub.pushN I Weighted.Data.same
  let N := σ.natT J.height
  let T := σ.strT J.table
  let R := Joint.keep J W G H B A q t
  Flip.Task.freeze W R (Joint.live W N T R q t) (Joint.paint J W G H B A q t) (test W N T)

def claim : OpenFormula Γ :=
  let p := task J W G H B A I q t
  .imp (Joint.premise J W G H B A q t)
    (.imp (.and (.leNum (.add I .one) G) (.leNum (.add (literal q) (literal (d-1))) B))
      (p.error d invert (p.answer d invert (d-1))))

theorem correct (ρ : Context M Γ) (hq : 1 ≤ q) (ht : 0 < t) (hd : 2 ≤ d) :
    (claim J W G H B A I q t d invert).Realize M.toLFPInterp ρ := by
  intro h h'
  obtain ⟨hb,ha,hn,hv,hs⟩ := (Joint.premise_iff M J W G H B A q t ρ).mp h
  simp only [OpenFormula.Realize,LFPNumTerm.eval,succ_le,literal_spec] at h'
  obtain ⟨hi,he⟩ := h'
  obtain ⟨hr,_,hl,_⟩ := Joint.restricted M J W G H B A q t ρ hq ht hb ha hn hv hs
  have e := (id_matches M ρ).pushN I
  unfold task
  apply Flip.Task.refute M _ _ _ _ _ d invert ρ hd
  · rw [Flip.Task.room_iff]
    simp only [Flip.Task.freeze,Joint.live_spec,e.evalN,e.evalS,hr.1]
    exact M.le_trans (addMonoR M (hl _ hi) _) he
  intro Z Z' hz
  simp only [test_iff,e.evalN,e.evalS]
  rw [Joint.live_spec,e.evalN,e.evalS] at hz
  exact Joint.depends M J W G H B A q t ρ hq ht hb ha hn hv hs _ hi Z Z' hz

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem derive (hΓ : ∀ s ∈ Γ, s = Sort2.str) (hq : 1 ≤ q) (ht : 0 < t) (hd : 2 ≤ d) :
    Proves PV₁ (sentence (claim J W G H B A I q t d invert)) :=
  (lift_proof hΓ (Ground.complete (fun D ξ => correct D J W G H B A I q t d invert ξ hq ht hd))).mono
    fragment_subset

def formula (q t d : ℕ) (invert : Bool) : OpenFormula Markers :=
  let w := LFPNumTerm.len (Γ := Markers) (.svar .here)
  let g := LFPNumTerm.len (Γ := Markers) (.svar (.there .here))
  let h := LFPNumTerm.len (Γ := Markers) (.svar (.there (.there .here)))
  let b := LFPNumTerm.len (Γ := Markers) (.svar (.there (.there (.there .here))))
  let a := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there .here))))
  let l := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there (.there .here)))))
  let x := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there (.there (.there .here))))))
  let z := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there (.there (.there (.there .here)))))))
  claim (packed w h l x) w g h b a (.len z) q t d invert

theorem proof (hq : 1 ≤ q) (ht : 0 < t) (hd : 2 ≤ d) : Proves PV₁ (sentence (formula q t d invert)) :=
  derive _ _ _ _ _ _ _ q t d invert (by simp [Markers]) hq ht hd

end SignedOutput


end FeasibleLowerBounds.Internal.Restriction
