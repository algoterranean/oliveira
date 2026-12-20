module
public import FeasibleLowerBounds.Difference

/-! Remove petals intersecting a reserved row and select the remaining petals by rank. Core vertices never count as intersections. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})
namespace Count

def wanted : OpenFormula [.num,.num,.num,.str] :=
  let i := LFPNumTerm.var (Γ := [.num,.num,.num,.str]) .here
  let a := LFPNumTerm.var (Γ := [.num,.num,.num,.str]) (.there (.there .here))
  let X := LFPStrTerm.svar (Γ := [.num,.num,.num,.str]) (.there (.there (.there .here)))
  .and (.bit X i) (.eqNum (term X i) a)

def selectTerm (X : LFPStrTerm Γ) (n a : LFPNumTerm Γ) :=
  LFPNumTerm.minNum (.var .here) wanted (.consNum n (.consNum a (.consStr X .nil)))

def select (X : M.Str) (n a : M.Num) :=
  M.minNumVal (.var .here) wanted (ScopedEnv.cons n (ScopedEnv.cons a (on M X)))

theorem select_spec (X : LFPStrTerm Γ) (n a : LFPNumTerm Γ) (ρ : Context M Γ) :
    (selectTerm X n a).eval M.toLFPInterp ρ = select M (X.eval M.toLFPInterp ρ)
      (n.eval M.toLFPInterp ρ) (a.eval M.toLFPInterp ρ) := rfl

theorem select_at {X : M.Str} {n a : M.Num} (h : M.lt a (total M X n)) :
    M.lt (select M X n a) n ∧ M.bit X (select M X n a) ∧ total M X (select M X n a) = a := by
  obtain ⟨i,hi,hb,he⟩ := index_surj M h
  exact Digit.found M (.var .here) wanted (ScopedEnv.cons n (ScopedEnv.cons a (on M X)))
    (i := i) hi ⟨hb,he⟩

end Count

namespace Clean
open Link Count

def term (w N : LFPNumTerm Γ) (T U D S : LFPStrTerm Γ) :=
  LFPStrTerm.compStr (.var (.there .here)) Petal.freeTest.toOpen
    (.consNum w (.consNum N (.consStr D (.consStr (diffTerm w S U) (.consStr T .nil)))))

variable (w N : M.Num) (T U D S : M.Str)

def flags := M.compStrVal (.var (.there .here)) Petal.freeTest.toOpen
    (Petal.data M T (diff M w S U) D w N)

theorem term_spec (W H : LFPNumTerm Γ) (A K R X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term W H A K R X).eval M.toLFPInterp ρ = flags M (W.eval M.toLFPInterp ρ)
      (H.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ) (K.eval M.toLFPInterp ρ)
      (R.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) := rfl

local notation "F" => flags M w N T U D S

theorem clean_iff (i : M.Num) :
    M.bit F i ↔ M.lt i N ∧ M.bit D i ∧
      ∀ v, M.lt v w → M.bit (diff M w S U) v → ¬M.bit T (coord M w i v) := by
  rw [flags,M.compStr_bit,M.realize_toOpen]
  rfl

theorem lost (h : Selection.separate M T U w N D) :
    M.le (total M (diff M N D F) N) (total M S w) := by
  let B := diff M N D F
  let V := diff M w S U
  have he := Mask.coverRows M T B V w N M.one
    (by
      intro v hv hx
      have hu := ((diff_iff _ _ _ _ _).mp hx).2.2
      apply singleton M
      intro i hi ha j hj hb
      obtain ⟨hd,_,ht⟩ := (Mask.col_iff M T B V w N hi hv).mp ha
      obtain ⟨hd',_,ht'⟩ := (Mask.col_iff M T B V w N hj hv).mp hb
      exact h i hi j hj v hv ((diff_iff _ _ _ _ _).mp hd).2.1
        ((diff_iff _ _ _ _ _).mp hd').2.1 hu ht ht')
    (by
      intro i hi hb
      obtain ⟨_,hd,hf⟩ := (diff_iff _ _ _ _ _).mp hb
      by_contra hn
      exact hf ((clean_iff M w N T U D S i).mpr
        ⟨hi,hd,fun v hv hx ht => hn ⟨v,hv,hx,ht⟩⟩))
  rw [mulComm,mulOne] at he
  exact M.le_trans he (diff_le M w S U)

theorem enough {p r t : M.Num} (hs : M.le (total M S w) r)
    (h : Selection.good M T U w N t (M.add p r) D) :
    M.le p (total M F N) := by
  have he := remainder M N D F fun i _ hb => ((clean_iff M w N T U D S i).mp hb).2.1
  rw [h.1] at he
  apply cancelLeR M (a := r)
  rw [← he]
  exact addMono M (reflN _ _) (M.le_trans (lost M w N T U D S h.2.2) hs)


def index (j : M.Num) := select M F N j
def petal (j : M.Num) := diff M w (row M T w (index M w N T U D S j)) U

variable {p r t : M.Num} (hs : M.le (total M S w) r)
    (h : Selection.good M T U w N t (M.add p r) D)
local notation "I" => index M w N T U D S
local notation "V" => petal M w N T U D S
include hs h

theorem valid {j : M.Num} (hj : M.lt j p) :
    M.lt (I j) N ∧ M.bit D (I j) ∧ total M F (I j) = j ∧
      ∀ v, M.lt v w → M.bit (diff M w S U) v → ¬M.bit T (coord M w (I j) v) := by
  obtain ⟨hi,hb,he⟩ := select_at M (ltLe M hj (enough M w N T U D S hs h))
  obtain ⟨_,hd,hh⟩ := (clean_iff M w N T U D S _).mp hb
  exact ⟨hi,hd,he,hh⟩

theorem width {j : M.Num} (hj : M.lt j p) :
    M.add (total M U w) (total M (V j) w) = t := by
  obtain ⟨hi,hd,_⟩ := valid M w N T U D S hs h hj
  have hf := h.2.1 _ hi hd
  exact (remainder M w _ _ (fits_sub M T w t U hf)).trans hf.1

theorem free {j v : M.Num} (hj : M.lt j p) (hv : M.bit (V j) v) : ¬ M.bit S v := by
  obtain ⟨_,_,_,hh⟩ := valid M w N T U D S hs h hj
  obtain ⟨hl,hx,hu⟩ := (diff_iff _ _ _ _ _).mp hv
  exact fun hy => hh _ hl ((diff_iff _ _ _ _ _).mpr ⟨hl,hy,hu⟩) ((entry _ _ _ _ _).mp hx).2

theorem disjoint {i j v : M.Num} (hi : M.lt i p) (hj : M.lt j p)
    (hx : M.bit (V i) v) (hy : M.bit (V j) v) : i = j := by
  obtain ⟨ha,hb,he,_⟩ := valid M w N T U D S hs h hi
  obtain ⟨hc,hd,hf,_⟩ := valid M w N T U D S hs h hj
  obtain ⟨hv,h₁,hu⟩ := (diff_iff _ _ _ _ _).mp hx
  have h₂ := ((diff_iff _ _ _ _ _).mp hy).2.1
  have eq := h.2.2 _ ha _ hc v hv hb hd hu ((entry _ _ _ _ _).mp h₁).2
    ((entry _ _ _ _ _).mp h₂).2
  exact he.symm.trans ((congrArg (total M F) eq).trans hf)

end Clean

end Internal
end FeasibleLowerBounds
