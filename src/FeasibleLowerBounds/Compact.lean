module
public import FeasibleLowerBounds.Matrix

/-! Compaction by prefix ranks and insertion of one replacement row in a VPV table. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Compact
open Link
variable (M : VPVModel.{u})

abbrev Args := [Sort2.num,.num,.str,.str,.str]

def args (w N : LFPNumTerm Γ) (T U X : LFPStrTerm Γ) : TermEnv Γ Args :=
  .consNum w (.consNum N (.consStr T (.consStr U (.consStr X .nil))))

def data (w N : M.Num) (T U X : M.Str) : Context M Args :=
  ScopedEnv.cons w (ScopedEnv.cons N (ScopedEnv.cons T (ScopedEnv.cons U (Count.on M X))))

def keepTest : OpenFormula (.num :: Args) :=
  let i := LFPNumTerm.var (Γ := .num :: Args) .here
  let w := LFPNumTerm.var (Γ := .num :: Args) (.there .here)
  let T := LFPStrTerm.svar (Γ := .num :: Args) (.there (.there (.there .here)))
  let U := LFPStrTerm.svar (Γ := .num :: Args) (.there (.there (.there (.there .here))))
  let D := LFPStrTerm.svar (Γ := .num :: Args)
    (.there (.there (.there (.there (.there .here)))))
  .and (.not (.bit D i)) (.not (.eqStr (rowTerm T w i) U))

def keptTerm (w N : LFPNumTerm Γ) (T U D : LFPStrTerm Γ) : LFPStrTerm Γ :=
  .compStr (.var (.there .here)) keepTest (args w N T U D)

def fromRow : Sigma0BFormula (.num :: Matrix.Cell Args) :=
  let i := LFPNumTerm.var (Γ := .num :: Matrix.Cell Args) .here
  let v := LFPNumTerm.var (Γ := .num :: Matrix.Cell Args) (.there .here)
  let j := LFPNumTerm.var (Γ := .num :: Matrix.Cell Args) (.there (.there .here))
  let w := LFPNumTerm.var (Γ := .num :: Matrix.Cell Args) (.there (.there (.there .here)))
  let T := LFPStrTerm.svar (Γ := .num :: Matrix.Cell Args)
    (.there (.there (.there (.there (.there .here)))))
  let R := LFPStrTerm.svar (Γ := .num :: Matrix.Cell Args)
    (.there (.there (.there (.there (.there (.there (.there .here)))))))
  .and (.bit R i) (.and (.eqNum (Count.term R i) j) (.bit T (.add (.mul i w) v)))

def spec : Sigma0BFormula (Matrix.Cell Args) :=
  let v := LFPNumTerm.var (Γ := Matrix.Cell Args) .here
  let j := LFPNumTerm.var (Γ := Matrix.Cell Args) (.there .here)
  let N := LFPNumTerm.var (Γ := Matrix.Cell Args) (.there (.there (.there .here)))
  let U := LFPStrTerm.svar (Γ := Matrix.Cell Args)
    (.there (.there (.there (.there (.there .here)))))
  let R := LFPStrTerm.svar (Γ := Matrix.Cell Args)
    (.there (.there (.there (.there (.there (.there .here))))))
  .or (.bEx N fromRow) (.and (.eqNum (Count.term R N) j) (.bit U v))

def packed : LFPStrTerm Args :=
  let w := LFPNumTerm.var (Γ := Args) .here
  let N := LFPNumTerm.var (Γ := Args) (.there .here)
  let R := LFPStrTerm.svar (Γ := Args) (.there (.there (.there (.there .here))))
  Matrix.term spec w (.add (Count.term R N) .one)

def replaceTerm (w N : LFPNumTerm Γ) (T U D : LFPStrTerm Γ) : LFPStrTerm Γ :=
  let R := keptTerm w N T U D
  let σ := Sub.pushN w (Sub.pushN N (Sub.pushS T (Sub.pushS U (Sub.pushS R
    (Sub.lift (fun i => nomatch i) : Sub [] Γ)))))
  σ.strT packed

def heightTerm (w N : LFPNumTerm Γ) (T U D : LFPStrTerm Γ) :=
  LFPNumTerm.add (Count.term (keptTerm w N T U D) N) .one

variable (w N : M.Num) (T U D : M.Str)

def kept := M.compStrVal (.var (.there .here)) keepTest (data M w N T U D)
def last := Count.total M (kept M w N T U D) N
def height := M.add (last M w N T U D) M.one

def replace := Matrix.make M spec (data M w N T U (kept M w N T U D)) w (height M w N T U D)

theorem keep_iff (i : M.Num) : M.bit (kept M w N T U D) i ↔
    M.lt i N ∧ ¬ M.bit D i ∧ row M T w i ≠ U := M.compStr_bit _ _ _ _

theorem bits {j v : M.Num} (hj : M.lt j (height M w N T U D)) (hv : M.lt v w) :
    M.bit (replace M w N T U D) (coord M w j v) ↔
      (∃ i, M.lt i N ∧ M.bit (kept M w N T U D) i ∧
        Count.total M (kept M w N T U D) i = j ∧ M.bit T (coord M w i v)) ∨
      (last M w N T U D = j ∧ M.bit U v) :=
  Matrix.at_cell _ _ _ _ _ hj hv

theorem length : M.le (M.len (replace M w N T U D)) (M.mul (height M w N T U D) w) :=
  Matrix.length _ _ _ _ _

theorem height_spec (a b : LFPNumTerm Γ) (X Y Z : LFPStrTerm Γ) (ρ : Context M Γ) :
    (heightTerm a b X Y Z).eval M.toLFPInterp ρ =
      height M (a.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ)
        (Y.eval M.toLFPInterp ρ) (Z.eval M.toLFPInterp ρ) := rfl

theorem replace_spec (a b : LFPNumTerm Γ) (X Y Z : LFPStrTerm Γ) (ρ : Context M Γ) :
    (replaceTerm a b X Y Z).eval M.toLFPInterp ρ =
      replace M (a.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ)
        (Y.eval M.toLFPInterp ρ) (Z.eval M.toLFPInterp ρ) := by
  have h : (Sub.lift (fun i => nomatch i) : Sub [] Γ).Matches M.toLFPInterp ρ ScopedEnv.empty :=
    ⟨(fun i => nomatch i),(fun i => nomatch i)⟩
  rw [replaceTerm]
  have h' := ((((h.pushS (keptTerm a b X Y Z)).pushS Y).pushS X).pushN b).pushN a
  exact (h'.evalS packed).trans (Matrix.term_spec _ _ _ _ _)


theorem decrease (hp : M.lt M.one (Count.total M D N)) :
    M.lt (height M w N T U D) N := by
  have h := Count.disjoint M (X := kept M w N T U D) (Y := D) N
    (fun i _ hi => ((keep_iff _ _ _ _ _ _ i).mp hi).2.1)
  exact ltLe M (addStrictL M _ hp) h

theorem before_last {i : M.Num} (hi : M.bit (kept M w N T U D) i) :
    M.lt (Count.total M (kept M w N T U D) i) (last M w N T U D) :=
  Count.index_lt M ((keep_iff _ _ _ _ _ _ i).mp hi).1 hi


theorem row_short (i : M.Num) : M.le (M.len (row M T w i)) w :=
  leFromBits M fun _ hj => ((entry _ _ _ _ _).mp hj).1

theorem row_ext {S V : M.Str} (hs : M.le (M.len S) w) (hv : M.le (M.len V) w)
    (h : ∀ j, M.lt j w → (M.bit S j ↔ M.bit V j)) : S = V := by
  apply M.str_ext
  intro j
  by_cases hj : M.lt j w
  · exact h j hj
  · exact iff_of_false (fun h => hj (ltLe M (M.l1 _ _ h) hs))
      (fun h => hj (ltLe M (M.l1 _ _ h) hv))

theorem rowKept {i : M.Num} (hi : M.bit (kept M w N T U D) i) :
    row M (replace M w N T U D) w (Count.total M (kept M w N T U D) i) = row M T w i := by
  have hl := before_last M w N T U D hi
  have hh := (M.b11 _ _).mp hl.1
  apply row_ext M w (row_short M w _ _) (row_short M w _ _)
  intro j hj
  rw [entry,entry,bits M w N T U D hh hj,and_iff_right hj,and_iff_right hj]
  refine ⟨?_,fun h => Or.inl ⟨i,((keep_iff _ _ _ _ _ _ _).mp hi).1,hi,rfl,h⟩⟩
  rintro (⟨a,_,ha,he,h⟩|⟨he,_⟩)
  · obtain rfl := Count.index_inj M ha hi he
    exact h
  · exact (hl.2 he.symm).elim

theorem rowLast (hu : M.le (M.len U) w) :
    row M (replace M w N T U D) w (last M w N T U D) = U := by
  apply row_ext M w (row_short M w _ _) hu
  intro j hj
  rw [entry,and_iff_right hj,bits M w N T U D (succN M _) hj]
  refine ⟨?_,fun h => Or.inr ⟨rfl,h⟩⟩
  rintro (⟨a,_,ha,he,_⟩|⟨_,h⟩)
  · exact ((before_last M w N T U D ha).2 he).elim
  · exact h

theorem source (hu : M.le (M.len U) w) {k : M.Num}
    (hk : M.lt k (height M w N T U D)) :
    let X := row M (replace M w N T U D) w k
    (k = last M w N T U D ∧ X = U) ∨
    ∃ i, M.lt i N ∧ M.bit (kept M w N T U D) i ∧
      Count.total M (kept M w N T U D) i = k ∧ X = row M T w i := by
  by_cases he : k = last M w N T U D
  · subst k
    exact Or.inl ⟨rfl,rowLast M w N T U D hu⟩
  have hl : M.lt k (last M w N T U D) := ⟨(M.b11 _ _).mpr hk,he⟩
  obtain ⟨i,hi,hb,rfl⟩ := Count.index_surj M hl
  exact Or.inr ⟨i,hi,hb,rfl,rowKept M w N T U D hb⟩

theorem unique (hu : M.le (M.len U) w) (ht : uniqueRows M T N w) :
    uniqueRows M (replace M w N T U D) (height M w N T U D) w := by
  intro i hi j hj he
  have eqn : row M (replace M w N T U D) w i = row M (replace M w N T U D) w j := by
    apply row_ext M w (row_short M w _ _) (row_short M w _ _)
    intro v hv
    rw [entry,entry,he v hv]
  rcases source M w N T U D hu hi with ⟨ei,ri⟩|⟨a,ha,hka,ei,ri⟩ <;>
    rcases source M w N T U D hu hj with ⟨ej,rj⟩|⟨b,hb,hkb,ej,rj⟩ <;>
    rw [ri,rj] at eqn
  · exact ei.trans ej.symm
  · exact (((keep_iff _ _ _ _ _ _ _).mp hkb).2.2 eqn.symm).elim
  · exact (((keep_iff _ _ _ _ _ _ _).mp hka).2.2 eqn).elim
  · have e : a = b := by
      apply ht a ha b hb
      intro v hv
      have h := congrArg (fun X => M.bit X v) eqn
      simpa only [entry,and_iff_right hv] using iff_of_eq h
    subst b
    exact ei.symm.trans ej

end Compact

end Internal
end FeasibleLowerBounds
