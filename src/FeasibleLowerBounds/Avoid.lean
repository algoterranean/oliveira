module
public import FeasibleLowerBounds.Transversal

/-! The positive selector works against an arbitrary internal table of forbidden sets with a sparse row mask. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Avoid
open Descent Link

abbrev Args := [Sort2.num,.num,.num,.num,.str,.str]
abbrev MatchArgs := [Sort2.num,.num,.str]

def matchCell (k : ℕ) : Sigma0BFormula (Matrix.Cell MatchArgs) :=
  let e := LFPNumTerm.var (Γ := Matrix.Cell MatchArgs) .here
  let i := LFPNumTerm.var (Γ := Matrix.Cell MatchArgs) (.there .here)
  let b := LFPNumTerm.var (Γ := Matrix.Cell MatchArgs) (.there (.there .here))
  let w := LFPNumTerm.var (Γ := Matrix.Cell MatchArgs) (.there (.there (.there .here)))
  let T := LFPStrTerm.svar (Γ := Matrix.Cell MatchArgs) (.there (.there (.there (.there .here))))
  .eqStr (rowTerm T w i) (Catalogue.term b k e)

def test (k : ℕ) : Sigma0BFormula (.num :: Args) :=
  let Γ := Sort2.num :: .num :: Args
  let i := LFPNumTerm.var (Γ := Γ) .here
  let e := LFPNumTerm.var (Γ := Γ) (.there .here)
  let b := LFPNumTerm.var (Γ := Γ) (.there (.there (.there .here)))
  let w := LFPNumTerm.var (Γ := Γ) (.there (.there (.there (.there .here))))
  let T := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there (.there (.there (.there .here))))))
  let D := LFPStrTerm.svar (Γ := Γ)
    (.there (.there (.there (.there (.there (.there (.there .here)))))))
  .bAll (.var (.there (.there (.there (.there .here)))))
    (.imp (.bit D i) (.not (.eqStr (rowTerm T w i) (Catalogue.term b k e))))

def indexTerm (k : ℕ) (b w h : LFPNumTerm Γ) (T D : LFPStrTerm Γ) :=
  LFPNumTerm.minNum (.var .here) (test k).toOpen
    (.consNum (powTerm b k) (.consNum b (.consNum w (.consNum h (.consStr T (.consStr D .nil))))))

def term (k : ℕ) (b w h : LFPNumTerm Γ) (T D : LFPStrTerm Γ) :=
  Catalogue.term b k (indexTerm k b w h T D)

variable (M : VPVModel.{u}) (k : ℕ) (b w h : M.Num) (T D : M.Str)

def data : Context M Args := ScopedEnv.cons (pow M b k) (ScopedEnv.cons b (ScopedEnv.cons w
  (ScopedEnv.cons h (ScopedEnv.cons T (Count.on M D)))))
def index := M.minNumVal (.var .here) (test k).toOpen (data M k b w h T D)
def choose := Catalogue.set M b k (index M k b w h T D)
def avoids (K : M.Str) := ∀ i, M.lt i h → M.bit D i → row M T w i ≠ K

theorem term_spec (k : ℕ) (B W H : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term k B W H X Y).eval M.toLFPInterp ρ =
      choose M k (B.eval M.toLFPInterp ρ) (W.eval M.toLFPInterp ρ)
        (H.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ) := by
  rw [term,Catalogue.term_spec,indexTerm,LFPNumTerm.eval,TermEnv.eval,powTerm_spec]
  rfl

theorem test_spec (e : M.Num) :
    (test k).toOpen.Realize M.toLFPInterp (ScopedEnv.cons e (data M k b w h T D)) ↔
    avoids M w h T D (Catalogue.set M b k e) := by
  rw [M.realize_toOpen]
  simp only [test,Sigma0BFormula.Realize,Catalogue.term_spec]
  rfl

def matchesAt := Matrix.make M (matchCell k) (ScopedEnv.cons b (ScopedEnv.cons w (Count.on M T)))
  (pow M b k) h

theorem matchesAt_spec {i e : M.Num} (hi : M.lt i h) (he : M.lt e (pow M b k)) :
    M.bit (matchesAt M k b w h T) (coord M (pow M b k) i e) ↔
      row M T w i = Catalogue.set M b k e := by
  rw [matchesAt,Matrix.at_cell _ _ _ _ _ hi he,matchCell,Sigma0BFormula.Realize,Catalogue.term_spec]
  rfl


theorem available (hs : M.lt (Count.total M D h) (pow M b k)) :
    ∃ e, M.lt e (pow M b k) ∧ avoids M w h T D (Catalogue.set M b k e) := by
  let L := pow M b k
  let Y := Count.allOnes M L
  let X := matchesAt M k b w h T
  by_contra hn
  have hc := Mask.coverCols M X D Y L h M.one
    (by
      intro i hi _
      apply Count.singleton M
      intro e he hf f hf' hg
      have u := (matchesAt_spec M k b w h T hi he).mp
        ((Mask.row_iff M X D Y L h hi he).mp hf).2.2
      have v := (matchesAt_spec M k b w h T hi hf').mp
        ((Mask.row_iff M X D Y L h hi hf').mp hg).2.2
      exact Catalogue.injective M b k he hf' (u.symm.trans v))
    (by
      intro e he _
      by_contra miss
      apply hn
      exact ⟨e,he,fun i hi hd heq =>
        miss ⟨i,hi,hd,(matchesAt_spec M k b w h T hi he).mpr heq⟩⟩)
  rw [Count.full M L Y (Count.all_bits M L),mulComm,mulOne] at hc
  exact hs.2 (M.b7 _ _ hs.1 hc)

theorem correct (hw : M.le (Catalogue.span M b k) w)
    (hs : M.lt (Count.total M D h) (pow M b k)) :
    let K := choose M k b w h T D
    M.le (M.len K) w ∧ Count.total M K w = Small.num M k ∧ avoids M w h T D K := by
  obtain ⟨e,he,hfree⟩ := available M k b w h T D hs
  have hv := Digit.found M (.var .here) (test k).toOpen (data M k b w h T D)
    (i := e) he ((test_spec M k b w h T D e).mpr hfree)
  exact ⟨M.le_trans (Catalogue.short M b k _) hw,
    Catalogue.size M b k hv.1 hw,(test_spec M k b w h T D _).mp hv.2⟩

end Avoid

end Internal
end FeasibleLowerBounds
