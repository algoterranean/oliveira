module
public import FeasibleLowerBounds.SignedClean

/-! Open induction preserves the one-sign-per-variable invariant across every stage, including frozen stages. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace SignedReduce
open Project CleanSigned Layer Layers Reduce Link
open Weighted.Data (shift shift_matches)
local notation "E" => M.toLFPInterp

def singleSign (L : LFPNumTerm Γ) (X : LFPStrTerm Γ) : OpenFormula Γ :=
  let σ : Sub Γ (.num :: .num :: Γ) := Sub.lift (fun i => .there (.there i))
  let a := LFPNumTerm.var (Γ := .num :: .num :: Γ) (.there .here)
  let b := LFPNumTerm.var (Γ := .num :: .num :: Γ) .here
  let v := Digit.divTerm (σ.natT L) (literal 2)
  .not (Matrix.someBelow L (.and (.bit (shift.strT X) (.var .here))
    (Matrix.someBelow (shift.natT L) (.and (.bit (σ.strT X) b)
      (.and (.eqNum (v a) (v b)) (.not (.eqNum a b)))))))

def consistentRows (L H : LFPNumTerm Γ) (X : LFPStrTerm Γ) : OpenFormula Γ :=
  .not (Matrix.someBelow H (.not (singleSign (shift.natT L)
    (rowTerm (shift.strT X) (shift.natT L) (.var .here)))))

theorem single_iff (L : LFPNumTerm Γ) (X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (singleSign L X).Realize E ρ ↔
      ∀ a, M.lt a (L.eval E ρ) → M.bit (X.eval E ρ) a →
      ∀ b, M.lt b (L.eval E ρ) → M.bit (X.eval E ρ) b →
        Incidence.varOf M (L.eval E ρ) a = Incidence.varOf M (L.eval E ρ) b → a = b := by
  have h (a b : M.Num) :
      (Sub.lift (fun i => .there (.there i)) : Sub Γ (.num :: .num :: Γ)).Matches E
        (ScopedEnv.cons b (ScopedEnv.cons a ρ)) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [singleSign,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,not_not,
    Digit.div_spec,literal_spec,(shift_matches M ρ _).evalN,(shift_matches M ρ _).evalS,
    (h _ _).evalN,(h _ _).evalS]
  rfl

theorem rows_iff (L H : LFPNumTerm Γ) (X : LFPStrTerm Γ) (ρ : Context M Γ)
    {w : M.Num} (he : L.eval E ρ = lanes M w) :
    (consistentRows L H X).Realize E ρ ↔ coherent M w (H.eval E ρ) (X.eval E ρ) := by
  simp only [consistentRows,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,not_not,
    single_iff,rowTerm_spec,(shift_matches M ρ _).evalN,(shift_matches M ρ _).evalS,he]
  rfl

variable (T : M.Str) (w N r P : M.Num) (q : ℕ)
local notation "L" => lanes M w

theorem core_consistent (K D : M.Str) {t : M.Num} (hp : M.lt M.one P)
    (h : SignedPetals.good M T K L N t P D) (hc : coherent M w N T) :
    consistent M w K := by
  have hh : M.lt M.zero (Count.total M D N) := by rw [h.1]; exact ltLe M (Signal.zero_lt M) hp.1
  obtain ⟨hi,hd,_⟩ := Count.select_at M hh
  have hs := fits_sub M T L t K (h.2.1 _ hi hd)
  exact fun a ha hx b hb hy => hc _ hi a ha (hs a ha hx) b hb (hs b hb hy)

theorem compact_consistent (K D : M.Str) (hk : M.le (M.len K) L)
    (hc : coherent M w N T) (hK : consistent M w K) :
    coherent M w (Compact.height M L N T K D) (Compact.replace M L N T K D) := by
  intro i hi
  rcases Compact.source M L N T K D hk hi with ⟨_,he⟩ | ⟨j,hj,_,_,he⟩
  · rw [he]; exact hK
  rw [he]; exact hc _ hj

def signsAt (q : ℕ) : OpenFormula Stage :=
  (Value.atStep q).propT (consistentRows n height table)

local notation "st" => SignedReduce.state M T L N r P q
local notation "S" => Reduce.rows M L N
local notation "H" => Reduce.h M L N
local notation "η" => ScopedEnv.cons (Count.empty M) (data M T L N r P)

theorem signs_iff (i : M.Num) : (signsAt q).Realize E (ScopedEnv.cons i η) ↔
    coherent M w (H (st i)) (S (st i)) := by
  rw [signsAt,(Value.atStep_spec M T (Count.empty M) L N r P q i).realize]
  exact rows_iff M _ _ _ _ (w := w) rfl

variable (hr : r = M.mul (num M 2) (num M q)) (hp : M.lt M.one P)
    (ht : regular M T (lanes M w) N q) (hs : M.le (M.len T) (M.mul N (lanes M w)))
include hr hp ht hs

theorem all_consistent (hc : coherent M w N T) (k : M.Num) :
    coherent M w (H (st k)) (S (st k)) := by
  apply (signs_iff M T w N r P q k).mp
  apply upto M (signsAt q) η k
  · apply (signs_iff M T w N r P q M.zero).mpr
    have e : st M.zero = Register.put M (M.mul N L) N T := Loop.base M (prog q) (data M T L N r P)
    rw [e,Reduce.h,Reduce.rows,Register.read_put M _ _ _ _ (reflN M N),Register.get_put M _ _ _ hs]
    exact hc
  intro i _ ih
  apply (signs_iff M T w N r P q _).mpr
  have hc' := (signs_iff M T w N r P q i).mp ih
  rw [state_succ M T L N r P q hr hp ht hs]
  by_cases hd : done M L N r P q (st i)
  · rw [freeze M T L N r P q i hd]
    exact hc'
  have hv := invariant M T L N r P q hr hp ht hs i
  let T' := S (st i)
  let m := H (st i)
  let Y := result M T' L m r P q
  let j := newN M T' L m r P q
  have hb : M.le j N := M.le_trans (step M T' L m r P q hr hp hv.2.2.1 hd).1.1 hv.2.1
  have hy : M.le (M.len Y) (M.mul N L) :=
    M.le_trans (Compact.length M _ _ _ _ _) (mulMonoR M hb L)
  obtain ⟨_,_,_,hg⟩ := extract M T' L m r P q hr hv.2.2.1.1 hd
  rw [active M T L N r P q i hd]
  change coherent M w (Register.read M _ _ (Register.put M (M.mul N L) j Y))
    (Register.get M _ (Register.put M (M.mul N L) j Y))
  rw [Register.read_put M _ _ _ _ hb,Register.get_put M _ _ _ hy]
  exact compact_consistent M T' w m _ _ (Family.core_short M T' L m r P q hd)
    hc' (core_consistent M T' w m P _ _ hp hg hc')

end SignedReduce


end FeasibleLowerBounds.Internal.Restriction
