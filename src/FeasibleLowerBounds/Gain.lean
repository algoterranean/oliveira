module
public import FeasibleLowerBounds.PrefixColor

/-! One factor of the simultaneous coloring score. Its gain is zero on a disagreement and a power of r otherwise. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Gain
open Descent Pattern Product
variable (M : VPVModel.{u}) (w r : M.Num) (q : ℕ) (v : M.Num) (Y : M.Str) (e : M.Num) (X : M.Str)
local notation "Q" => pow M r q

def exponent := M.add (Gap.gap M r (Count.total M X w)) (Count.total M X v)

open Classical in
noncomputable def gain :=
  if realizes M v r q Y e X then power M Q r (exponent M w r v X) else M.zero

noncomputable def factor := Gap.gap M Q (gain M w r q v Y e X)

def expTerm (W R V : LFPNumTerm Γ) (T : LFPStrTerm Γ) :=
  LFPNumTerm.add (Gap.term R (Count.term T W)) (Count.term T V)

def term (W R : LFPNumTerm Γ) (q : ℕ) (V : LFPNumTerm Γ) (Z : LFPStrTerm Γ)
    (a : LFPNumTerm Γ) (T : LFPStrTerm Γ) :=
  let x := powerTerm (powTerm R q) R (expTerm W R V T)
  LFPNumTerm.len (Branch.cond (agrees V R q Z a T) (Partial.ones x) (Partial.ones .zero))

def factorTerm (W R : LFPNumTerm Γ) (q : ℕ) (V : LFPNumTerm Γ) (Z : LFPStrTerm Γ)
    (a : LFPNumTerm Γ) (T : LFPStrTerm Γ) :=
  Gap.term (powTerm R q) (term W R q V Z a T)

local notation "E" => M.toLFPInterp
theorem term_spec (W R : LFPNumTerm Γ) (V : LFPNumTerm Γ) (Z : LFPStrTerm Γ)
    (a : LFPNumTerm Γ) (T : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term W R q V Z a T).eval E ρ =
      gain M (W.eval E ρ) (R.eval E ρ) q (V.eval E ρ) (Z.eval E ρ) (a.eval E ρ) (T.eval E ρ) := by
  have h := agrees_spec M V R q Z a T ρ
  rw [term,LFPNumTerm.eval,gain]
  split
  next ht =>
    rw [Branch.cond_yes M _ _ _ _ (h.mpr ht),Partial.length_ones,power_spec,powTerm_spec]
    rfl
  next ht =>
    rw [Branch.cond_no M _ _ _ _ (mt h.mp ht),Partial.length_ones]
    rfl

theorem factor_spec (W R : LFPNumTerm Γ) (V : LFPNumTerm Γ) (Z : LFPStrTerm Γ)
    (a : LFPNumTerm Γ) (T : LFPStrTerm Γ) (ρ : Context M Γ) :
    (factorTerm W R q V Z a T).eval E ρ =
      factor M (W.eval E ρ) (R.eval E ρ) q (V.eval E ρ) (Z.eval E ρ) (a.eval E ρ) (T.eval E ρ) := by
  rw [factorTerm,Gap.term_spec,term_spec,powTerm_spec]
  rfl

theorem exp_end (hs : M.le (Count.total M X w) r) : exponent M w r w X = r := by
  rw [exponent,addComm,Gap.equation M hs]

theorem exp_le (hs : M.le (Count.total M X w) r) (hv : M.le v w) :
    M.le (exponent M w r v X) r := by
  have he := addMono M (reflN M (Gap.gap M r (Count.total M X w))) (Count.prefix_le M X hv)
  exact M.le_trans he (by rw [addComm,Gap.equation M hs]; exact reflN _ _)

theorem exp_step (hx : M.bit X v) :
    exponent M w r (M.add v M.one) X = M.add (exponent M w r v X) M.one := by
  rw [exponent,Count.hit M hx,M.b4]; rfl

variable (hr : M.le M.one r)
include hr

theorem bound : M.le (gain M w r q v Y e X) Q := by
  rw [gain]
  split
  · exact Product.bounded M base _ _ (fixed_fits M r q hr).start _
  exact M.b9 _

theorem add_factor : M.add (gain M w r q v Y e X) (factor M w r q v Y e X) = Q :=
  Gap.equation M (bound M w r q v Y e X hr)

theorem factor_le : M.le (factor M w r q v Y e X) Q := by
  have he := add_factor M w r q v Y e X hr
  rw [addComm] at he
  exact M.le_trans (M.b8 _ _) (show M.le (M.add (factor M w r q v Y e X) (gain M w r q v Y e X)) Q by
    rw [he]; exact reflN _ _)

variable (hsize : M.le (Count.total M X w) r) (he : r = Small.num M q)
include hsize he

theorem initial : M.le (factor M w r q M.zero Y e X) (Gap.gap M Q M.one) := by
  apply Gap.antitone M _ (bound M w r q _ _ _ _ hr)
  have hz : realizes M M.zero r q Y e X := fun _ h => (ltZero M _ h).elim
  rw [gain,ite_eq_left hz]
  obtain ⟨i,hi,h⟩ := Small.below M (exp_le M w r M.zero X hsize (M.b9 _) |> fun h =>
    M.le_trans h (show M.le r (Small.num M q) by rw [← he]; exact reflN _ _))
  rw [h,fixed M r q hr i hi]
  exact Small.pow_mono M hr (Nat.zero_le i)


omit hr hsize he in
theorem miss {c : M.Num} (hc : M.lt c r) (hx : ¬M.bit X v) :
    gain M w r q (M.add v M.one) (Palette.write M r v Y c) e X = gain M w r q v Y e X := by
  have ha := (write_iff M v r q Y e X hc).trans (and_iff_left (fun hb => (hx hb).elim))
  by_cases h : realizes M v r q Y e X
  · rw [gain,gain,ite_eq_left (ha.mpr h),ite_eq_left h,exponent,Count.miss M hx]
    rfl
  rw [gain,gain,ite_eq_right (mt ha.mp h),ite_eq_right h]

omit hr hsize he in
theorem factor_miss {c : M.Num} (hc : M.lt c r) (hx : ¬M.bit X v) :
    factor M w r q (M.add v M.one) (Palette.write M r v Y c) e X = factor M w r q v Y e X := by
  rw [factor,miss M w r q v Y e X hc hx]
  rfl

omit hr hsize he in
theorem failure (hx : ¬ realizes M w r q Y e X) : factor M w r q w Y e X = Q := by
  rw [factor,gain,ite_eq_right hx,Gap.zero]

theorem success (hx : realizes M w r q Y e X) : factor M w r q w Y e X = M.zero := by
  rw [factor,gain,ite_eq_left hx,exp_end M w r X hsize]
  have h : power M Q r r = Q := by
    exact (congrArg (power M Q r) he).trans (fixed M r q hr q le_rfl)
  rw [h,Gap.self]

local notation "Y₁" => Palette.write M r v Y
local notation "v₁" => M.add v M.one
theorem average (hv : M.lt v w) (hw : M.lt e Q) :
    Colors.sum M (fun c => gain M w r q v₁ (Y₁ c) e X) q = M.mul r (gain M w r q v Y e X) := by
  have hc : ∀ c, M.lt c (Small.num M q) → M.lt c r := fun c h => he.symm ▸ h
  by_cases hx : M.bit X v
  case neg =>
    exact (Colors.equal M _ q _ (fun c h => miss M w r q v Y e X (hc c h) hx)).trans
      (congrArg (fun a => M.mul a (gain M w r q v Y e X)) he.symm)
  let a := digit M r q e (Count.total M X v)
  have ha : M.lt a r := Pattern.bounded M r q hw (ltLe M (Count.index_lt M hv hx)
    (M.le_trans hsize (by rw [← he]; exact reflN _ _)))
  have ha' : M.lt a (Small.num M q) := by rw [← he]; exact ha
  have hz (c : M.Num) (h : M.lt c (Small.num M q)) (hn : c ≠ a) :
      gain M w r q v₁ (Y₁ c) e X = M.zero := by
    apply ite_eq_right
    exact fun hy => hn (((write_iff M v r q Y e X (hc c h)).mp hy).2 hx)
  rw [Colors.single M _ q ha' hz]
  have hh : realizes M v₁ r q (Y₁ a) e X ↔ realizes M v r q Y e X :=
    (write_iff M v r q Y e X ha).trans (and_iff_left (fun _ => rfl))
  by_cases hy : realizes M v r q Y e X
  · have hi := exp_le M w r v₁ X hsize ((succ_le M).mpr hv)
    rw [exp_step M w r v X hx,succ_le] at hi
    have hi' : M.lt (exponent M w r v X) (Small.num M q) := by rw [← he]; exact hi
    rw [gain,gain,ite_eq_left hy,ite_eq_left (hh.mpr hy),exp_step M w r v X hx,
      (fixed_fits M r q hr).step hi',mulComm]
  rw [gain,gain,ite_eq_right hy,ite_eq_right (mt hh.mp hy),M.b5]

theorem factor_average (hv : M.lt v w) (hw : M.lt e Q) :
    Colors.sum M (fun c => factor M w r q v₁ (Y₁ c) e X) q = M.mul r (factor M w r q v Y e X) := by
  let F := fun c => gain M w r q v₁ (Y₁ c) e X
  let G := fun c => factor M w r q v₁ (Y₁ c) e X
  have ha := Colors.equal M (fun c => M.add (F c) (G c)) q Q
    (fun c _ => add_factor M w r q v₁ (Y₁ c) e X hr)
  rw [Colors.add,← he] at ha
  apply addCancelL M (a := M.mul r (gain M w r q v Y e X))
  rw [← mulAdd,add_factor M w r q v Y e X hr,← average M w r q v Y e X hr hsize he hv hw]
  exact ha

end Gain

end Internal
end FeasibleLowerBounds
