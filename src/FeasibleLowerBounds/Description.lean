module
public import FeasibleLowerBounds.Board

/-! VPV terms for reading a circuit, evaluating it, computing the final register and constructing the positive error graph. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


structure Description (Γ : List Sort2) where
  H : LFPNumTerm Γ
  tag : LFPStrTerm Γ
  L : LFPStrTerm Γ
  R : LFPStrTerm Γ
  leftOn : LFPStrTerm Γ
  leftSet : LFPStrTerm Γ
  rightOn : LFPStrTerm Γ
  rightSet : LFPStrTerm Γ

namespace Description

variable (J : Description Γ) (W C r P : LFPNumTerm Γ) (q : ℕ)

def yes (G : LFPStrTerm Γ) : OpenFormula Γ :=
  let X := Source.bitsTerm W (.add J.H .one) J.leftOn J.leftSet G
  let Y := Source.bitsTerm W J.H J.rightOn J.rightSet G
  let T := Signal.term J.H J.tag J.L J.R X Y
  .bit (Wire.portTerm J.H .one J.L X T J.H) .zero

def first := Source.bankTerm W C (.add J.H .one) J.leftOn J.leftSet
def second := Source.bankTerm W C J.H J.rightOn J.rightSet
def sweep := GateScan.term q W C r P J.H J.tag J.L J.R (J.first W C) (J.second W C)
def out := Wire.portTerm J.H (GateScan.stride W C) J.L (J.first W C) (J.sweep W C r P q) J.H

def empty := OpenFormula.eqNum (Register.readTerm (.mul C W) C (J.out W C r P q)) .zero

def miss (b : LFPNumTerm Γ) :=
  Graph.plantTerm W (GateScan.pickTerm q b W C r P J.H J.tag J.L J.R (J.first W C) (J.second W C))

def badSource (W N : LFPNumTerm Γ) (X T : LFPStrTerm Γ) :=
  let sh : Sub Γ (.num :: Γ) := Sub.lift (fun v => .there v)
  let V := sh.natT W
  let c := Count.term (Link.rowTerm (sh.strT T) V (.var .here)) V
  Matrix.someBelow N (.and (.bit (sh.strT X) (.var .here))
    (.not (.or (.eqNum c .zero) (.eqNum c (.add .one .one)))))

def valid := OpenFormula.and (.not (badSource W (.add J.H .one) J.leftOn J.leftSet))
  (.not (badSource W J.H J.rightOn J.rightSet))

variable (M : VPVModel.{u}) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp

def read : Board M :=
  ⟨⟨J.H.eval E ρ,J.tag.eval E ρ,J.L.eval E ρ,J.R.eval E ρ⟩,
    ⟨J.leftOn.eval E ρ,J.leftSet.eval E ρ⟩,⟨J.rightOn.eval E ρ,J.rightSet.eval E ρ⟩⟩

local notation "D" => J.read M ρ
local notation "w" => W.eval E ρ
local notation "m" => C.eval E ρ
local notation "a" => r.eval E ρ
local notation "p" => P.eval E ρ

theorem yes_spec (G : LFPStrTerm Γ) :
    (J.yes W G).Realize E ρ ↔ (D).yes w (G.eval E ρ) := by
  rw [yes,OpenFormula.Realize,Wire.port_spec,Signal.term_spec,Source.bits_spec,Source.bits_spec]
  rfl

theorem first_spec : (J.first W C).eval E ρ = (D).first w m := rfl
theorem second_spec : (J.second W C).eval E ρ = (D).second w m := rfl

theorem sweep_spec : (J.sweep W C r P q).eval E ρ =
    GateScan.run M w m a p q (D).D ((D).first w m) ((D).second w m) := by
  rw [sweep,GateScan.term_spec,first_spec,second_spec]
  rfl

theorem output_spec : (J.out W C r P q).eval E ρ = (D).output w m a p q := by
  rw [out,Wire.port_spec,sweep_spec,first_spec]
  rfl

theorem empty_spec : (J.empty W C r P q).Realize E ρ ↔ (D).empty w m a p q := by
  rw [empty,OpenFormula.Realize,Register.read_spec,output_spec]
  rfl

theorem miss_spec (b : LFPNumTerm Γ) :
    (J.miss W C r P q b).eval E ρ = (D).miss w m a p q (b.eval E ρ) := by
  rw [miss,Graph.plant_spec,GateScan.pick_spec,first_spec,second_spec]
  rfl

theorem source_spec (N : LFPNumTerm Γ) (X T : LFPStrTerm Γ) :
    ¬ (badSource W N X T).Realize E ρ ↔ ∀ i, M.lt i (N.eval E ρ) →
      Source.valid M w ⟨X.eval E ρ,T.eval E ρ⟩ i := by
  rw [badSource,Matrix.someBelow_iff]
  simp only [not_exists,not_and]
  refine forall_congr' fun i => imp_congr Iff.rfl ?_
  have he : (Sub.lift (fun v => .there v) : Sub Γ (.num :: Γ)).Matches E
      (ScopedEnv.cons i ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [OpenFormula.Realize,Count.term_spec,Link.rowTerm_spec,he.evalS,he.evalN,not_and,not_not]
  rfl

theorem valid_spec : (J.valid W).Realize E ρ ↔ (D).valid w := by
  simp only [valid,OpenFormula.Realize,source_spec]
  apply and_congr _ Iff.rfl
  exact forall_congr' fun i => imp_congr (M.b11 _ _).symm Iff.rfl


/-- A concrete VPV graph term and a verified mismatch, for the empty-output
branch at arbitrary internal lengths. -/
theorem positive (b : LFPNumTerm Γ)
    (hp : Bank.Params M m a p q)
    (hw : M.le (Catalogue.span M (b.eval E ρ) (q+1)) w)
    (hs : M.lt (M.mul (J.H.eval E ρ) (Batch.charge M a p q)) (Descent.pow M (b.eval E ρ) (q+1)))
    (hv : (J.valid W).Realize E ρ)
    (he : (J.empty W C r P q).Realize E ρ) :
    let G := J.miss W C r P q b
    Graph.simple M w (G.eval E ρ) ∧ (Graph.test (q+1) W G).Realize E ρ ∧
      ¬ (J.yes W G).Realize E ρ := by
  have h := (D).positive w m a p q hp ((J.valid_spec W M ρ).mp hv)
    (b.eval E ρ) hw hs ((J.empty_spec W C r P q M ρ).mp he)
  have ht := GateScan.positive M w m a p q (D).D ((D).first w m) ((D).second w m)
    hp ((D).sources w m a p q hp ((J.valid_spec W M ρ).mp hv)) (b.eval E ρ) hw hs
  have hg := Graph.has_plant M w ((D).choice w m a p q (b.eval E ρ)) (q+1) ht.1 ht.2.1
  dsimp only
  rw [Graph.test_spec,yes_spec,miss_spec]
  exact ⟨h.1,hg,fun hn => h.2 ⟨fun _ => hg,fun _ => hn⟩⟩

end Description

end Internal
end FeasibleLowerBounds
