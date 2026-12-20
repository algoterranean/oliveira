module
public import FeasibleLowerBounds.WideWiring

/-! A scan lemma for model-size rows. The induction formula contains only an index comparison and one bit of the given transcript. No induction on an arbitrary external predicate is used. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Wide
open Link
variable {M : VPVModel.{0}}

def signed (positive : Bool) (p : Prop) := if positive then p else ¬p

theorem complement (positive : Bool) (p : Prop) : signed (!positive) p ↔ ¬signed positive p := by
  cases positive <;> simp [signed]

def guard (positive : Bool) : OpenFormula [.num,.num,.num,.str] :=
  let k := LFPNumTerm.var (Γ := [.num,.num,.num,.str]) .here
  let a := LFPNumTerm.var (Γ := [.num,.num,.num,.str]) (.there .here)
  let b := LFPNumTerm.var (Γ := [.num,.num,.num,.str]) (.there (.there .here))
  let p := OpenFormula.bit (.svar (.there (.there (.there .here)))) (.add b k)
  .imp (.leNum a k) (if positive then p else .not p)

variable (M : VPVModel.{0}) (T : M.Str) (base : M.Num) (positive : Bool)
def atBit (k : M.Num) := signed positive (M.bit T (M.add base k))

theorem reach {a l : M.Num} (ha : M.le a l) (hb : atBit M T base positive a)
    (hs : ∀ k, M.le a k → M.lt k l → atBit M T base positive k →
      atBit M T base positive (M.add k M.one)) : atBit M T base positive l := by
  let ρ : Context M [.num,.num,.str] := ScopedEnv.cons a (ScopedEnv.cons base (Count.on M T))
  have e (k : M.Num) :
      (guard positive).Realize M.toLFPInterp (ScopedEnv.cons k ρ) ↔
        (M.le a k → atBit M T base positive k) := by cases positive <;> rfl
  apply (e l).mp _ ha
  apply upto M (guard positive) ρ
  · exact (e _).mpr fun h => (M.b7 _ _ h (M.b9 _)) ▸ hb
  intro k hk ih
  apply (e _).mpr
  intro h
  by_cases he : a = M.add k M.one
  · exact he ▸ hb
  have he' := (M.b11 _ _).mpr ⟨h,he⟩
  exact hs k he' hk ((e k).mp ih he')

theorem row_and (l : M.Num) (P : M.Num → Prop)
    (init : atBit M T base positive M.zero ↔ P M.zero)
    (step : ∀ k, M.lt k l → (atBit M T base positive (M.add k M.one) ↔
      atBit M T base positive k ∧ P (M.add k M.one))) :
    atBit M T base positive l ↔ ∀ j, M.lt j (M.add l M.one) → P j := by
  constructor
  · intro h j hj
    have hj' := (M.b11 _ _).mpr hj
    have a : atBit M T base positive j := by
      by_contra hn
      have neg (i : M.Num) : atBit M T base (!positive) i ↔ ¬atBit M T base positive i :=
        complement ..
      refine (neg l).mp (reach M T base (!positive) hj' ((neg j).mpr hn) ?_) h
      intro k _ hk e
      exact (neg _).mpr fun f => (neg k).mp e ((step k hk).mp f).1
    by_cases hz : j = M.zero
    · subst j; exact init.mp a
    have he := M.b12'' _ hz
    have hp : M.lt (M.pd j) l := (succ_le M).mp (by rw [he]; exact hj')
    exact he ▸ ((step _ hp).mp (he.symm ▸ a)).2
  intro h
  exact reach M T base positive (M.b9 l) (init.mpr (h _ ((M.b11 _ _).mp (M.b9 l))))
    fun k _ hkl hh => (step _ hkl).mpr ⟨hh,h _ ((M.b11 _ _).mp ((succ_le M).mpr hkl))⟩

end Wide

end FeasibleLowerBounds.Internal.Oliveira
