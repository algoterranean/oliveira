module
public import FeasibleLowerBounds.Polarity

/-! Exact doubling for a signed partial assignment, with width q independent of the binary alphabet. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace PolarGain
open Product Polarity
variable (w r : M.Num) (q : ℕ) (v : M.Num) (Y H X : M.Str)
local notation "Q" => pow M r q

open Classical in
noncomputable def gain :=
  if realizes M v r Y H X then power M Q r (Gain.exponent M w (num M q) v X) else M.zero

noncomputable def factor := Gap.gap M Q (gain M w r q v Y H X)

def term (W R : LFPNumTerm Γ) (q : ℕ) (V : LFPNumTerm Γ) (Z : LFPStrTerm Γ)
    (a : LFPStrTerm Γ) (T : LFPStrTerm Γ) :=
  let x := powerTerm (powTerm R q) R (Gain.expTerm W (literal q) V T)
  LFPNumTerm.len (Branch.cond (agrees V R Z a T) (Partial.ones x) (Partial.ones .zero))

def factorTerm (W R : LFPNumTerm Γ) (q : ℕ) (V : LFPNumTerm Γ) (Z : LFPStrTerm Γ)
    (a : LFPStrTerm Γ) (T : LFPStrTerm Γ) :=
  Gap.term (powTerm R q) (term W R q V Z a T)

local notation "E" => M.toLFPInterp
theorem term_spec (W R : LFPNumTerm Γ) (V : LFPNumTerm Γ) (Z : LFPStrTerm Γ)
    (a : LFPStrTerm Γ) (T : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term W R q V Z a T).eval E ρ =
      gain M (W.eval E ρ) (R.eval E ρ) q (V.eval E ρ) (Z.eval E ρ) (a.eval E ρ) (T.eval E ρ) := by
  have h := agrees_spec M V R Z a T ρ
  rw [term,LFPNumTerm.eval,gain]
  split
  next ht =>
    rw [Branch.cond_yes M _ _ _ _ (h.mpr ht),Partial.length_ones,power_spec,powTerm_spec,Gain.expTerm,LFPNumTerm.eval,Gap.term_spec,literal_spec]
    rfl
  next ht =>
    rw [Branch.cond_no M _ _ _ _ (mt h.mp ht),Partial.length_ones]
    rfl

theorem factor_spec (W R : LFPNumTerm Γ) (V : LFPNumTerm Γ) (Z : LFPStrTerm Γ)
    (a : LFPStrTerm Γ) (T : LFPStrTerm Γ) (ρ : Context M Γ) :
    (factorTerm W R q V Z a T).eval E ρ =
      factor M (W.eval E ρ) (R.eval E ρ) q (V.eval E ρ) (Z.eval E ρ) (a.eval E ρ) (T.eval E ρ) := by
  rw [factorTerm,Gap.term_spec,term_spec,powTerm_spec]
  rfl

variable (hr : M.le M.one r)
include hr

theorem bound : M.le (gain M w r q v Y H X) Q := by
  rw [gain]
  split
  · exact Product.bounded M base _ _ (fixed_fits M r q hr).start _
  exact M.b9 _

theorem add_factor : M.add (gain M w r q v Y H X) (factor M w r q v Y H X) = Q :=
  Gap.equation M (bound M w r q v Y H X hr)

theorem factor_le : M.le (factor M w r q v Y H X) Q := by
  have he := add_factor M w r q v Y H X hr
  rw [addComm] at he
  exact M.le_trans (M.b8 _ _) (show M.le (M.add (factor M w r q v Y H X) (gain M w r q v Y H X)) Q by
    rw [he]; exact reflN _ _)

variable (hsize : M.le (Count.total M X w) (num M q))
include hsize

theorem initial : M.le (factor M w r q M.zero Y H X) (Gap.gap M Q M.one) := by
  apply Gap.antitone M _ (bound M w r q _ _ _ _ hr)
  have hz : realizes M M.zero r Y H X := fun _ h => (ltZero M _ h).elim
  rw [gain,ite_eq_left hz]
  obtain ⟨i,hi,h⟩ := Small.below M (Gain.exp_le M w (num M q) M.zero X hsize (M.b9 _))
  rw [h,fixed M r q hr i hi]
  exact Small.pow_mono M hr (Nat.zero_le i)


omit hr hsize in
theorem miss {c : M.Num} (hc : M.lt c r) (hx : ¬M.bit X v) :
    gain M w r q (M.add v M.one) (Palette.write M r v Y c) H X = gain M w r q v Y H X := by
  have ha := (write_iff M v r Y H X hc).trans (and_iff_left (fun hb => (hx hb).elim))
  by_cases h : realizes M v r Y H X
  · rw [gain,gain,ite_eq_left (ha.mpr h),ite_eq_left h,Gain.exponent,Count.miss M hx]
    rfl
  rw [gain,gain,ite_eq_right (mt ha.mp h),ite_eq_right h]

omit hr hsize in
theorem factor_miss {c : M.Num} (hc : M.lt c r) (hx : ¬M.bit X v) :
    factor M w r q (M.add v M.one) (Palette.write M r v Y c) H X = factor M w r q v Y H X := by
  rw [factor,miss M w r q v Y H X hc hx]
  rfl

omit hr hsize in
theorem failure (hx : ¬ realizes M w r Y H X) : factor M w r q w Y H X = Q := by
  rw [factor,gain,ite_eq_right hx,Gap.zero]

local notation "Y₁" => Palette.write M r v Y
local notation "v₁" => M.add v M.one
variable (he : r = Small.num M 2)
include he

theorem average (hv : M.lt v w) :
    Colors.sum M (fun c => gain M w r q v₁ (Y₁ c) H X) 2 = M.mul r (gain M w r q v Y H X) := by
  have hc : ∀ c, M.lt c (Small.num M 2) → M.lt c r := fun c h => he.symm ▸ h
  by_cases hx : M.bit X v
  case neg =>
    exact (Colors.equal M _ 2 _ (fun c h => miss M w r q v Y H X (hc c h) hx)).trans
      (congrArg (fun a => M.mul a (gain M w r q v Y H X)) he.symm)
  let a := want M H v
  have ha' := want_lt M H v
  have ha := hc a ha'
  have hz (c : M.Num) (h : M.lt c (Small.num M 2)) (hn : c ≠ a) :
      gain M w r q v₁ (Y₁ c) H X = M.zero := by
    apply ite_eq_right
    exact fun hy => hn (((write_iff M v r Y H X (hc c h)).mp hy).2 hx)
  rw [Colors.single M _ 2 ha' hz]
  have hh : realizes M v₁ r (Y₁ a) H X ↔ realizes M v r Y H X :=
    (write_iff M v r Y H X ha).trans (and_iff_left (fun _ => rfl))
  by_cases hy : realizes M v r Y H X
  · have hi := Gain.exp_le M w (num M q) v₁ X hsize ((succ_le M).mpr hv)
    rw [Gain.exp_step M w (num M q) v X hx,succ_le] at hi
    have hi' : M.lt (Gain.exponent M w (num M q) v X) (Small.num M q) := hi
    rw [gain,gain,ite_eq_left hy,ite_eq_left (hh.mpr hy),Gain.exp_step M w (num M q) v X hx,
      (fixed_fits M r q hr).step hi',mulComm]
  rw [gain,gain,ite_eq_right hy,ite_eq_right (mt hh.mp hy),M.b5]

theorem factor_average (hv : M.lt v w) :
    Colors.sum M (fun c => factor M w r q v₁ (Y₁ c) H X) 2 = M.mul r (factor M w r q v Y H X) := by
  let F := fun c => gain M w r q v₁ (Y₁ c) H X
  let G := fun c => factor M w r q v₁ (Y₁ c) H X
  have ha := Colors.equal M (fun c => M.add (F c) (G c)) 2 Q
    (fun c _ => add_factor M w r q v₁ (Y₁ c) H X hr)
  rw [Colors.add,← he] at ha
  apply addCancelL M (a := M.mul r (gain M w r q v Y H X))
  rw [← mulAdd,add_factor M w r q v Y H X hr,← average M w r q v Y H X hr hsize he hv]
  exact ha

end PolarGain


end FeasibleLowerBounds.Internal.Restriction
