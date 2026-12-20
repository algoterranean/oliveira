module
public import FeasibleLowerBounds.SignedLoss

/-! The j-th clean alternative is a signed mask. A match forces an actual selected row off the core under every admissible completion. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace CleanSigned
open Count Link Incidence Project

def footprintTerm (W H : LFPNumTerm Γ) (A B E : LFPStrTerm Γ) :=
  Project.term W (Petal.usedTerm A B E (laneTerm W) H) false

def choiceTerm (W H : LFPNumTerm Γ) (A B E S : LFPStrTerm Γ) (J : LFPNumTerm Γ) (s : Bool) :=
  let n := laneTerm W
  let F := Clean.term n H A B E (pullTerm W S)
  let X := diffTerm n (rowTerm A n (selectTerm F H J)) B
  Project.term W X s

theorem footprint_spec (W H : LFPNumTerm Γ) (A B E : LFPStrTerm Γ) (ρ : Context M Γ) :
    (footprintTerm W H A B E).eval M.toLFPInterp ρ = footprint M (W.eval M.toLFPInterp ρ)
      (H.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ)
      (E.eval M.toLFPInterp ρ) := by
  simp only [footprintTerm,Project.term_spec,Petal.usedTerm,LFPStrTerm.eval,TermEnv.eval,
    laneTerm,LFPNumTerm.eval,literal_spec]
  rfl

variable (w N : M.Num) (T K D R : M.Str)
local notation "L" => lanes M w
local notation "F" => flags M w N T K D R
local notation "I" => Clean.index M L N T K D (pull M w R)
local notation "X" => Clean.petal M L N T K D (pull M w R)

def choice (s : Bool) (j : M.Num) := mask M w (X j) s

theorem choice_spec (W H : LFPNumTerm Γ) (A B E S : LFPStrTerm Γ) (J : LFPNumTerm Γ)
    (s : Bool) (ρ : Context M Γ) :
    (choiceTerm W H A B E S J s).eval M.toLFPInterp ρ = choice M (W.eval M.toLFPInterp ρ)
      (H.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ)
      (E.eval M.toLFPInterp ρ) (S.eval M.toLFPInterp ρ) s (J.eval M.toLFPInterp ρ) := by
  simp only [choiceTerm,Project.term_spec,diff_spec,rowTerm_spec,select_spec,Clean.term_spec,
    pullTerm,LFPStrTerm.eval,TermEnv.eval,laneTerm,LFPNumTerm.eval,literal_spec]
  rfl

def coherent := ∀ i, M.lt i N → consistent M w (row M T L i)

def extendsOn (Y V : M.Str) := ∀ a, M.lt a L → ¬ M.bit R (varOf M L a) →
  Palette.color M (num M 2) Y (varOf M L a) = sign M w a → M.bit V a

local notation "C" => choice M w N T K D R
variable {p r t P : M.Num} (hs : M.le (Sparse.overlap M w (footprint M w N T K D) R) r)
    (h : SignedPetals.good M T K (lanes M w) N t P D) (hp : M.le (M.add p r) P)

include hs h hp

theorem valid {j : M.Num} (hj : M.lt j p) :
    M.lt (I j) N ∧ M.bit D (I j) ∧ total M F (I j) = j ∧
    ∀ a, M.bit (X j) a → ¬M.bit R (varOf M L a) := by
  obtain ⟨hi,hb,he⟩ := select_at M (ltLe M hj (enough M w N T K D R hs h hp))
  obtain ⟨_,hd,hh⟩ := (Clean.clean_iff ..).mp hb
  refine ⟨hi,hd,he,?_⟩
  intro a hx hr
  obtain ⟨ha,ht,hk⟩ := (diff_iff ..).mp hx
  exact hh a ha ((diff_iff ..).mpr ⟨ha,(pull_iff ..).mpr ⟨ha,hr⟩,hk⟩) ((entry ..).mp ht).2

theorem small (ht : M.le t r) : Demands.small M w r p (C false) := by
  constructor
  · intro j hj
    obtain ⟨hi,hd,_⟩ := valid M w N T K D R hs h hp hj
    refine M.le_trans (Project.width M w (X j)) (M.le_trans (diff_le M _ _ _) ?_)
    have he : total M (row M T L (I j)) L = t := (h.2.1 _ hi hd).1
    rw [he]
    exact ht
  intro i j v hi hj hv hv'
  obtain ⟨a,ha,hx,e⟩ := (support ..).mp hv
  obtain ⟨b,hb,hy,e'⟩ := (support ..).mp hv'
  obtain ⟨hi,hd,ei,_⟩ := valid M w N T K D R hs h hp hi
  obtain ⟨hj,hd',ej,_⟩ := valid M w N T K D R hs h hp hj
  obtain ⟨_,ht,hk⟩ := (diff_iff ..).mp hx
  obtain ⟨_,ht',hk'⟩ := (diff_iff ..).mp hy
  have hij := h.2.2 _ hi _ hj a ha b hb hd hd' hk ((entry ..).mp ht).2 hk'
    ((entry ..).mp ht').2 (e.trans e'.symm)
  exact ei.symm.trans ((congrArg (total M F) hij).trans ej)

theorem hit (hc : coherent M w N T) {j : M.Num} (hj : M.lt j p) (Y V : M.Str)
    (hy : Polarity.realizes M w (num M 2) Y (C true j) (C false j))
    (hv : extendsOn M w R Y V) : SignedReduce.Value.hit M L N T K D V := by
  obtain ⟨hi,hd,_,hr⟩ := valid M w N T K D R hs h hp hj
  have hco : consistent M w (X j) := by
    intro a ha hx b hb hy
    exact hc _ hi a ha ((diff_iff ..).mp hx).2.1 b hb ((diff_iff ..).mp hy).2.1
  refine ⟨_,hi,hd,?_⟩
  intro a ha hx hk
  have hb : M.bit (X j) a := (diff_iff ..).mpr ⟨ha,hx,hk⟩
  exact hv a ha (hr a hb) ((hy _ (Project.range M w ha).1
    ((support ..).mpr ⟨a,ha,hb,rfl⟩)).trans (polarity M w _ hco ha hb))

end CleanSigned


end FeasibleLowerBounds.Internal.Restriction
