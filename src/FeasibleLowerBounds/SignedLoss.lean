module
public import FeasibleLowerBounds.SignedProjection

/-! Charge each discarded petal to a different retained variable, counting the intersection with the selected support only. -/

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

def pulled : OpenFormula [.num,.num,.str] :=
  .bit (.svar (.there (.there .here))) (Digit.divTerm (.var (.there .here)) (literal 2) (.var .here))

def pullTerm (W : LFPNumTerm Γ) (R : LFPStrTerm Γ) :=
  LFPStrTerm.compStr (.var .here) pulled (.consNum (laneTerm W) (.consStr R .nil))

def edge : Sigma0BFormula (Matrix.Cell [.num,.str,.str]) :=
  let a := LFPNumTerm.var (Γ := [.num,.num,.num,.num,.str,.str]) .here
  let v := LFPNumTerm.var (Γ := [.num,.num,.num,.num,.str,.str]) (.there .here)
  let i := LFPNumTerm.var (Γ := [.num,.num,.num,.num,.str,.str]) (.there (.there .here))
  let n := LFPNumTerm.var (Γ := [.num,.num,.num,.num,.str,.str]) (.there (.there (.there .here)))
  .bEx (.var (.there (.there .here))) (.and (.not (.bit
    (.svar (.there (.there (.there (.there .here))))) a))
      (.and (.bit (.svar (.there (.there (.there (.there (.there .here)))))) (.add (.mul i n) a))
        (.eqNum (Digit.divTerm n (literal 2) a) v)))

variable (w N : M.Num) (T K D R : M.Str)
local notation "L" => lanes M w
def pull := M.compStrVal (.var .here) pulled (ScopedEnv.cons L (on M R))
def graph := Matrix.make M edge (ScopedEnv.cons L (ScopedEnv.cons K (on M T))) w N
def footprint := mask M w (Petal.used M T K D L N) false
def flags := Clean.flags M L N T K D (pull M w R)
local notation "G" => graph M w N T K
local notation "U" => footprint M w N T K D
local notation "F" => flags M w N T K D R

theorem pull_iff (a : M.Num) :
    M.bit (pull M w R) a ↔ M.lt a L ∧ M.bit R (varOf M L a) := by
  simp only [pull,M.compStr_bit,pulled,OpenFormula.Realize,Digit.div_spec,literal_spec]
  rfl

theorem edge_iff {i v : M.Num} (hi : M.lt i N) (hv : M.lt v w) :
    M.bit G (coord M w i v) ↔ ∃ a, M.lt a L ∧ ¬M.bit K a ∧ M.bit T (coord M L i a) ∧ varOf M L a = v := by
  rw [graph,Matrix.at_cell M _ _ _ _ hi hv]
  simp only [edge,Sigma0BFormula.Realize,Digit.div_spec,literal_spec]
  rfl

theorem size {t P r : M.Num} (ht : M.le t r) (hg : SignedPetals.good M T K L N t P D) :
    M.le (total M U w) (M.mul r P) := by
  have h := Petal.used_le M T K D L N t hg.2.1
  rw [hg.1] at h
  exact M.le_trans (Project.width M w _) (M.le_trans h (mulMonoR M ht _))

theorem lost (h : SignedPetals.separate M T K L N D) :
    M.le (total M (diff M N D F) N) (Sparse.overlap M w U R) := by
  let B := diff M N D F
  let V := inter M w U R
  have he := Mask.coverRows M G B V w N M.one
    (by
      intro v hv _
      apply singleton M
      intro i hi ha j hj hb
      obtain ⟨hd,_,ht⟩ := (Mask.col_iff M G B V w N hi hv).mp ha
      obtain ⟨hd',_,ht'⟩ := (Mask.col_iff M G B V w N hj hv).mp hb
      obtain ⟨a,ha,ha',ha'',ea⟩ := (edge_iff M w N T K hi hv).mp ht
      obtain ⟨b,hb,hb',hb'',eb⟩ := (edge_iff M w N T K hj hv).mp ht'
      exact h i hi j hj a ha b hb ((diff_iff ..).mp hd).2.1 ((diff_iff ..).mp hd').2.1
        ha' ha'' hb' hb'' (ea.trans eb.symm))
    (by
      intro i hi hb
      obtain ⟨_,hd,hf⟩ := (diff_iff ..).mp hb
      by_contra hn
      apply hf
      refine (Clean.clean_iff ..).mpr ⟨hi,hd,?_⟩
      intro a ha hx ht
      obtain ⟨_,hp,hk⟩ := (diff_iff ..).mp hx
      have hv := (Project.range M w ha).1
      refine hn ⟨_,hv,(and_iff ..).mpr ⟨hv,?_,((pull_iff ..).mp hp).2⟩,
        (edge_iff M w N T K hi hv).mpr ⟨a,ha,hk,ht,rfl⟩⟩
      exact (support ..).mpr ⟨a,ha,(Petal.used_iff ..).mpr ⟨ha,i,hi,hd,hk,ht⟩,rfl⟩)
  rw [mulComm,mulOne] at he
  exact he

theorem enough {p r t P : M.Num} (hs : M.le (Sparse.overlap M w U R) r)
    (h : SignedPetals.good M T K L N t P D) (hp : M.le (M.add p r) P) :
    M.le p (total M F N) := by
  have he := remainder M N D F fun i _ hb => ((Clean.clean_iff ..).mp hb).2.1
  rw [h.1] at he
  apply cancelLeR M (a := r)
  exact M.le_trans hp (he ▸ addMono M (reflN _ _) (M.le_trans (lost M w N T K D R h.2.2) hs))

end CleanSigned


end FeasibleLowerBounds.Internal.Restriction
