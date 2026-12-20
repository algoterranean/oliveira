module
public import FeasibleLowerBounds.Pack

/-! Build the uncompressed families of an AND or OR gate. Positions are bounded internally and duplicate rows are removed. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Raw
open Link

abbrev Args := [Sort2.num,.num,.num,.num,.num,.num,.str,.str]
def w0 : LFPNumTerm Args := .var .here
def a0 : LFPNumTerm Args := .var (.there .here)
def b0 : LFPNumTerm Args := .var (.there (.there .here))
def r0 : LFPNumTerm Args := .var (.there (.there (.there .here)))
def p0 : LFPNumTerm Args := .var (.there (.there (.there (.there .here))))
def m0 : LFPNumTerm Args := .var (.there (.there (.there (.there (.there .here)))))
def X : LFPStrTerm Args := .svar (.there (.there (.there (.there (.there (.there .here))))))
def Y : LFPStrTerm Args := .svar (.there (.there (.there (.there (.there (.there (.there .here)))))))
abbrev Stage := Sort2.num :: Args
def sh : Sub Args Stage := Sub.lift (fun i => .there i)
def two : LFPNumTerm Args := .add .one .one
def pos : LFPNumTerm Stage := .var .here

def product : Candidates Args :=
  let i := Digit.divTerm (sh.natT a0) (sh.natT b0) pos
  let j := Digit.remTerm (sh.natT a0) (sh.natT b0) pos
  let w := sh.natT w0
  let V := Count.combine false w (rowTerm (sh.strT X) w i) (rowTerm (sh.strT Y) w j)
  ⟨w0,.mul a0 b0,V,.leNum (Count.term V w) (sh.natT r0)⟩

def joinSide := Digit.divTerm (sh.natT two) (sh.natT m0) pos
def joinIdx := Digit.remTerm (sh.natT two) (sh.natT m0) pos
def isLeft := OpenFormula.eqNum joinSide .zero

def merge : Candidates Args :=
  let V := Branch.cond isLeft (rowTerm (sh.strT X) (sh.natT w0) joinIdx)
    (rowTerm (sh.strT Y) (sh.natT w0) joinIdx)
  ⟨w0,.mul two m0,V,
    .or (.and isLeft (.not (.leNum (sh.natT a0) joinIdx)))
      (.and (.not isLeft) (.not (.leNum (sh.natT b0) joinIdx)))⟩

def op : Bool → Candidates Args
  | true => product
  | false => merge

variable (M : VPVModel.{u}) (S T : M.Str) (w a b r P C : M.Num)

def data : Context M Args :=
  ScopedEnv.cons w (ScopedEnv.cons a (ScopedEnv.cons b (ScopedEnv.cons r
    (ScopedEnv.cons P (ScopedEnv.cons C (ScopedEnv.cons S (Count.on M T)))))))

def joint (i j : M.Num) := Count.union M w (row M S w i) (row M T w j)
def side (e : M.Num) := Digit.div M (M.add M.one M.one) C e
def idx (e : M.Num) := Digit.rem M (M.add M.one M.one) C e
def left (e : M.Num) := side M C e = M.zero

local notation "ρ" => data M S T w a b r P C

theorem at_product (e : M.Num) :
    product.atPos M ρ e = joint M S T w (Digit.div M a b e) (Digit.rem M a b e) := rfl

theorem take_product (e : M.Num) : product.ok M ρ e ↔
    M.le (Count.total M (joint M S T w (Digit.div M a b e) (Digit.rem M a b e)) w) r := Iff.rfl

theorem at_left (e : M.Num) (hl : left M C e) :
    merge.atPos M ρ e = row M S w (idx M C e) :=
  Branch.cond_yes M isLeft (ScopedEnv.cons e ρ) _ _ hl

theorem at_right (e : M.Num) (hr : ¬left M C e) :
    merge.atPos M ρ e = row M T w (idx M C e) :=
  Branch.cond_no M isLeft (ScopedEnv.cons e ρ) _ _ hr

theorem take_merge (e : M.Num) : merge.ok M ρ e ↔
    (left M C e ∧ M.lt (idx M C e) a) ∨ (¬left M C e ∧ M.lt (idx M C e) b) := by
  have he (x y : M.Num) : ¬M.le x y ↔ M.lt y x :=
    ⟨Descent.notLe M,fun h hh => h.2 (M.b7 _ _ h.1 hh)⟩
  exact or_congr (and_congr Iff.rfl (he _ _)) (and_congr Iff.rfl (he _ _))

theorem fits (d : Bool) : (op d).fits M ρ := by
  intro e _ _
  cases d
  · by_cases h : left M C e
    · rw [op,at_left M S T w a b r P C e h]
      exact Compact.row_short _ _ _ _
    rw [op,at_right M S T w a b r P C e h]
    exact Compact.row_short _ _ _ _
  · rw [op,at_product]
    exact leFromBits M fun _ hb => ((Count.or_iff _ _ _ _ _).mp hb).1


theorem union_ne {U V : M.Str} (hu : Count.total M U w ≠ M.one)
    (hv : Count.total M V w ≠ M.one) : Count.total M (Count.union M w U V) w ≠ M.one := by
  intro he
  have zero (W : M.Str) (hW : Count.total M W w ≠ M.one)
      (h : ∀ i, M.lt i w → M.bit W i → M.bit (Count.union M w U V) i) :
      ∀ i, M.lt i w → ¬ M.bit W i := by
    have hl := Count.mono M h
    rw [he] at hl
    apply (Count.zero_iff M W w).mp
    by_contra hn
    exact hW (M.b7 _ _ hl (one_le M hn))
  have h₁ := zero U hu (fun i hi h => (Count.or_iff _ _ _ _ _).mpr ⟨hi,.inl h⟩)
  have h₂ := zero V hv (fun i hi h => (Count.or_iff _ _ _ _ _).mpr ⟨hi,.inr h⟩)
  have hz : Count.total M (Count.union M w U V) w = M.zero :=
    Count.no_hits M (fun i hi h => ((Count.or_iff _ _ _ _ _).mp h).2.elim (h₁ i hi) (h₂ i hi))
  have hlt := succN M M.zero
  rw [zeroAdd] at hlt
  exact hlt.2 (hz.symm.trans he)

theorem regular (d : Bool) (hs : Family.regular M S w a r) (ht : Family.regular M T w b r) :
    Family.regular M ((op d).table M ρ) w ((op d).h M ρ) r := by
  cases d <;> apply Candidates.regular _ M ρ (fits M S T w a b r P C _) <;> intro e he ho
  · rcases (take_merge M S T w a b r P C e).mp ho with ⟨h,hi⟩|⟨h,hi⟩
    · rw [op,at_left M S T w a b r P C e h]
      exact hs.2 _ hi
    · rw [op,at_right M S T w a b r P C e h]
      exact ht.2 _ hi
  · obtain ⟨hi,hj,_⟩ := Digit.split M a b e he
    rw [op,at_product]
    exact ⟨(take_product M S T w a b r P C e).mp ho,
      union_ne M w (hs.2 _ hi).2 (ht.2 _ hj).2⟩

theorem capacity (d : Bool) (ha : M.le a C) (hb : M.le b C) (hc : M.lt M.one C) :
    M.le ((op d).h M ρ) (M.mul C C) := by
  apply M.le_trans (Count.bounded M ((op d).selected M ρ) ((op d).n M ρ))
  cases d
  · exact mulMonoR M ((succ_le M).mpr hc) _
  · exact M.le_trans (mulMonoR M ha _) (mulMonoL M _ hb)

end Raw

end Internal
end FeasibleLowerBounds
