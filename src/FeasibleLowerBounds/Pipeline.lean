module
public import FeasibleLowerBounds.Tabulate

/-! From a single circuit scan to one transversal safe at all gates. No input banks for internal wires are assumed. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Batch
def selectTerm (q : ℕ) (b H C W : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) :=
  let σ := Sub.pushN H (Sub.pushN C (Sub.pushN W (Sub.pushS X (Sub.pushS Y Sub.empty))))
  Avoid.term (q+1) b W (σ.natT Z) (σ.strT logTerm) (σ.strT (flagTerm q))

theorem select_spec (M : VPVModel.{u}) (q : ℕ) (b H C W : LFPNumTerm Γ) (X Y : LFPStrTerm Γ)
    (ρ : Context M Γ) :
    (selectTerm q b H C W X Y).eval M.toLFPInterp ρ =
      selected M (X.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ)
        (H.eval M.toLFPInterp ρ) (C.eval M.toLFPInterp ρ) (W.eval M.toLFPInterp ρ)
        q (b.eval M.toLFPInterp ρ) := by
  have hs := (((((Sub.empty_match M ρ).pushS Y).pushS X).pushN W).pushN C).pushN H
  rw [selectTerm,Avoid.term_spec,hs.evalN,hs.evalS,hs.evalS]
  have hl := log_spec M (X.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ)
    (H.eval M.toLFPInterp ρ) (C.eval M.toLFPInterp ρ) (W.eval M.toLFPInterp ρ)
  have hf := flags_spec M (X.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ)
    (H.eval M.toLFPInterp ρ) (C.eval M.toLFPInterp ρ) (W.eval M.toLFPInterp ρ) q
  unfold data Count.on at hl hf
  rw [hl,hf]
  rfl

end Batch

namespace GateScan

def pickTerm (q : ℕ) (b W C R H s : LFPNumTerm Γ) (F L U X Y : LFPStrTerm Γ) :=
  let T := term q W C R H s F L U X Y
  Batch.selectTerm q b s C W (Wire.materialize s (stride W C) L X T)
    (Wire.materialize s (stride W C) U Y T)

variable (M : VPVModel.{u}) (w C r P : M.Num) (q : ℕ) (D : Net M) (X Y : M.Str)

local notation "V" => Reduce.cap M w C
local notation "T" => run M w C r P q D X Y
def leftBank := Wire.bank M D.H V D.L X T
def rightBank := Wire.bank M D.H V D.R Y T
local notation "S₁" => leftBank M w C r P q D X Y
local notation "S₂" => rightBank M w C r P q D X Y
def pick (b : M.Num) := Batch.selected M S₁ S₂ D.H C w q b

theorem pick_spec (b W B R H s : LFPNumTerm Γ) (F L U A Z : LFPStrTerm Γ) (ρ : Context M Γ) :
    (pickTerm q b W B R H s F L U A Z).eval M.toLFPInterp ρ =
      pick M (W.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ)
        (R.eval M.toLFPInterp ρ) (H.eval M.toLFPInterp ρ) q
        ⟨s.eval M.toLFPInterp ρ,F.eval M.toLFPInterp ρ,L.eval M.toLFPInterp ρ,U.eval M.toLFPInterp ρ⟩
        (A.eval M.toLFPInterp ρ) (Z.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ) := by
  rw [pickTerm,Batch.select_spec,Wire.materialize_spec,Wire.materialize_spec,term_spec]
  rfl


local notation "A" => lhs M w C r P q D X Y
local notation "B" => rhs M w C r P q D X Y

theorem left_record {i : M.Num} (hi : M.lt i D.H) : Batch.record M S₁ C w i = A i :=
  Wire.bank_row M D.H V D.L X T hi

theorem right_record {i : M.Num} (hi : M.lt i D.H) : Batch.record M S₂ C w i = B i :=
  Wire.bank_row M D.H V D.R Y T hi

def safe (K : M.Str) := ∀ i, M.lt i D.H → Combine.safe M w C r (A i) (B i) K
def requests (G : M.Str) :=
  ∀ i, M.lt i D.H → Combine.requests M w C r P q (D.op i) (A i) (B i) G

variable (hp : Bank.Params M C r P q) (hs : sources M w C r P q D X Y)
include hp hs

theorem valid_banks :
    Batch.valid M S₁ D.H C w r P q ∧ Batch.valid M S₂ D.H C w r P q := by
  constructor
  · intro i hi
    change Bank.good M w C r P q (Batch.record M S₁ C w i)
    rw [left_record M w C r P q D X Y hi]
    exact (records M w C r P q D X Y hp hs hi).1
  intro i hi
  change Bank.good M w C r P q (Batch.record M S₂ C w i)
  rw [right_record M w C r P q D X Y hi]
  exact (records M w C r P q D X Y hp hs hi).2

theorem positive (b : M.Num) (hw : M.le (Catalogue.span M b (q+1)) w)
    (hsmall : M.lt (M.mul D.H (Batch.charge M r P q)) (Descent.pow M b (q+1))) :
    let K := pick M w C r P q D X Y b
    M.le (M.len K) w ∧ Count.total M K w = Small.num M (q+1) ∧ safe M w C r P q D X Y K := by
  obtain ⟨hl,hr⟩ := valid_banks M w C r P q D X Y hp hs
  obtain ⟨hb,he,hk⟩ := Batch.positive M S₁ S₂ D.H C w r P q hp.rank hl hr b hw hsmall
  refine ⟨hb,he,fun i hi => ?_⟩
  rw [← left_record M w C r P q D X Y hi,← right_record M w C r P q D X Y hi]
  exact hk i hi

end GateScan

end Internal
end FeasibleLowerBounds
