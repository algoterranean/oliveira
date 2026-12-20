module
public import FeasibleLowerBounds.SignedTableProof

/-! Semantics of a signed reduction for an arbitrary mask of true literals. The mask may come from any assignment. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace SignedReduce
namespace Value
open Link Layer Layers Reduce
open Weighted.Data (shift shift_matches)

def holds (w : M.Num) (V X : M.Str) := ∀ i, M.lt i w → M.bit X i → M.bit V i
def dnf (w N : M.Num) (T V : M.Str) := ∃ i, M.lt i N ∧ holds M w V (row M T w i)
def hit (w N : M.Num) (T K D V : M.Str) :=
  ∃ i, M.lt i N ∧ M.bit D i ∧ ∀ v, M.lt v w → M.bit (row M T w i) v → ¬M.bit K v → M.bit V v

variable (T V : M.Str) (w N r P : M.Num) (q : ℕ)

theorem exact_step (K D : M.Str) (hk : M.le (M.len K) w)
    (hs : ∀ i, M.lt i N → M.bit D i → contains M T w i K)
    (hh : hit M w N T K D V) :
    dnf M w (Compact.height M w N T K D) (Compact.replace M w N T K D) V ↔ dnf M w N T V := by
  constructor
  · rintro ⟨j,hj,h⟩
    rcases Compact.source M w N T K D hk hj with ⟨_,he⟩|⟨i,hi,_,_,he⟩
    · rw [he] at h
      obtain ⟨i,hi,hd,hp⟩ := hh
      refine ⟨i,hi,fun v hv hv' => ?_⟩
      by_cases hc : M.bit K v
      · exact h v hv hc
      exact hp v hv hv' hc
    rw [he] at h
    exact ⟨i,hi,h⟩
  · rintro ⟨i,hi,h⟩
    by_cases ha : M.bit (Compact.kept M w N T K D) i
    · exact ⟨_,ltLe M (Compact.before_last M w N T K D ha) (succN M _).1,
        by rw [Compact.rowKept M w N T K D ha]; exact h⟩
    refine ⟨_,succN M _,?_⟩
    rw [Compact.rowLast M w N T K D hk]
    by_cases hd : M.bit D i
    · exact fun v hv hc => h v hv ((entry ..).mpr ⟨hv,hs i hi hd v hv hc⟩)
    have he : row M T w i = K := by
      by_contra hn
      exact ha ((Compact.keep_iff ..).mpr ⟨hi,hd,hn⟩)
    rwa [he] at h

def subsetTest (a : LFPNumTerm Γ) (v x : LFPStrTerm Γ) :=
  OpenFormula.not (Matrix.someBelow a (.and (.bit (Weighted.Data.shift.strT x) (.var .here))
    (.not (.bit (Weighted.Data.shift.strT v) (.var .here)))))

def test (a b : LFPNumTerm Γ) (x v : LFPStrTerm Γ) :=
  let σ := Weighted.Data.shift (Γ := Γ)
  Matrix.someBelow b (subsetTest (σ.natT a) (σ.strT v)
    (rowTerm (σ.strT x) (σ.natT a) (.var .here)))

def success (a b : LFPNumTerm Γ) (x k marks v : LFPStrTerm Γ) :=
  let σ := Weighted.Data.shift (Γ := Γ)
  let y := rowTerm (σ.strT x) (σ.natT a) (.var .here)
  Matrix.someBelow b (.and (.bit (σ.strT marks) (.var .here))
    (subsetTest (σ.natT a) (σ.strT v) (Flip.minusTerm (σ.natT a) y (σ.strT k))))

local notation "E" => M.toLFPInterp
variable (a b : LFPNumTerm Γ) (x k marks v : LFPStrTerm Γ) (ρ : Context M Γ)

theorem subset_iff :
    (subsetTest a v x).Realize E ρ ↔ holds M (a.eval E ρ) (v.eval E ρ) (x.eval E ρ) := by
  simp only [subsetTest,OpenFormula.Realize,Matrix.someBelow_iff,LFPNumTerm.eval,
    (shift_matches M ρ _).evalS,not_exists,not_and,not_not]
  rfl

theorem test_iff : (test a b x v).Realize E ρ ↔
    dnf M (a.eval E ρ) (b.eval E ρ) (x.eval E ρ) (v.eval E ρ) := by
  simp only [test,Matrix.someBelow_iff,subset_iff,rowTerm_spec,LFPNumTerm.eval,
    (shift_matches M ρ _).evalS,(shift_matches M ρ _).evalN]
  rfl

theorem minus_eval : (Flip.minusTerm a x k).eval E ρ =
    Flip.minus M (a.eval E ρ) (x.eval E ρ) (k.eval E ρ) := rfl

theorem success_iff : (success a b x k marks v).Realize E ρ ↔
    hit M (a.eval E ρ) (b.eval E ρ) (x.eval E ρ) (k.eval E ρ) (marks.eval E ρ) (v.eval E ρ) := by
  simp only [success,Matrix.someBelow_iff,OpenFormula.Realize,subset_iff,minus_eval,
    rowTerm_spec,LFPNumTerm.eval,(shift_matches M ρ _).evalS,(shift_matches M ρ _).evalN]
  apply exists_congr
  intro i
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  apply forall_congr'
  intro u
  exact imp_congr_right fun hu => by
    simp [Flip.minus_iff,hu]
    rfl

def regAt (q : ℕ) : Sub Stage Stage :=
  Sub.pushN (.var .here) (Sub.pushS ((prog q).state (.var .here) sh) sh)

def atStep (q : ℕ) := curr.after (regAt q)

def condition (q : ℕ) : OpenFormula Stage :=
  let σ := atStep q
  .imp (.not (σ.propT (Layers.clean (layers q))))
    (success (σ.natT n) (σ.natT height) (σ.strT table)
      (σ.strT (pick core (layers q))) (σ.strT (pick petals (layers q))) buf)

def evalAt (q : ℕ) : OpenFormula Stage :=
  let σ := atStep q
  test (σ.natT n) (σ.natT height) (σ.strT table) buf

def same (q : ℕ) : OpenFormula Stage :=
  Flip.eqv (evalAt q) (test (sh.natT n) (sh.natT height) (sh.strT table) buf)

local notation "st" => SignedReduce.state M T w N r P q
local notation "S" => Reduce.rows M w N
local notation "H" => Reduce.h M w N
local notation "η" => ScopedEnv.cons V (data M T w N r P)

theorem atStep_spec (i : M.Num) :
    (atStep q).Matches E (ScopedEnv.cons i η) (data M (S (st i)) w (H (st i)) r P) := by
  have h : sh.Matches E (ScopedEnv.cons i η) (data M T w N r P) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  have he : ((prog q).state (.var .here) sh).eval E (ScopedEnv.cons i η) = st i := by
    simp only [Loop.state,LFPStrTerm.eval,h.tuple]
    rfl
  have hi := (h.pushS ((prog q).state (.var .here) sh)).pushN (.var .here)
  rw [he] at hi
  exact (curr_spec M T w N r P i (st i)).after M hi

theorem eval_iff (i : M.Num) :
    (evalAt q).Realize E (ScopedEnv.cons i η) ↔ dnf M w (H (st i)) (S (st i)) V := by
  have he := atStep_spec M T V w N r P q i
  simp only [evalAt,test_iff,he.evalN,he.evalS]
  rfl

theorem condition_iff (i : M.Num) :
    (condition q).Realize E (ScopedEnv.cons i η) ↔ (¬done M w N r P q (st i) →
      hit M w (H (st i)) (S (st i)) (U M (S (st i)) w (H (st i)) r P q)
        (D M (S (st i)) w (H (st i)) r P q) V) := by
  have he := atStep_spec M T V w N r P q i
  simp only [condition,OpenFormula.Realize,he.realize,success_iff,he.evalN,he.evalS]
  rfl

theorem same_iff (i : M.Num) : (same q).Realize E (ScopedEnv.cons i η) ↔
    (dnf M w (H (st i)) (S (st i)) V ↔ dnf M w N T V) := by
  rw [same,Flip.eqv_iff,eval_iff,test_iff]
  rfl

variable (hr : r = M.mul (num M 2) (num M q)) (hp : M.lt M.one P)
    (ht : regular M T w N q) (hs : M.le (M.len T) (M.mul N w))

include hr hp ht hs in
theorem preserve (i : M.Num) (hc : (condition q).Realize E (ScopedEnv.cons i η)) :
    dnf M w (H (st (M.add i M.one))) (S (st (M.add i M.one))) V ↔
      dnf M w (H (st i)) (S (st i)) V := by
  rw [state_succ M T w N r P q hr hp ht hs]
  by_cases hd : done M w N r P q (st i)
  · rw [freeze M T w N r P q i hd]
  have hv := invariant M T w N r P q hr hp ht hs i
  let X := st i
  let T' := S X
  let m := H X
  let Y := result M T' w m r P q
  let k := newN M T' w m r P q
  have hb : M.le k N := M.le_trans (step M T' w m r P q hr hp hv.2.2.1 hd).1.1 hv.2.1
  have hy : M.le (M.len Y) (M.mul N w) :=
    M.le_trans (Compact.length M _ _ _ _ _) (mulMonoR M hb w)
  obtain ⟨t,_,_,hg⟩ := extract M T' w m r P q hr hv.2.2.1.1 hd
  rw [active M T w N r P q i hd]
  change dnf M w (Register.read M _ _ (Register.put M (M.mul N w) k Y))
    (Register.get M _ (Register.put M (M.mul N w) k Y)) V ↔ _
  rw [Register.read_put M _ _ _ _ hb,Register.get_put M _ _ _ hy]
  exact exact_step M T' V w m _ _ (Family.core_short M T' w m r P q hd)
    (fun j hj he => (hg.2.1 j hj he).2) ((condition_iff M T V w N r P q i).mp hc hd)

include hr hp ht hs in
theorem exact_chain (hall : ∀ i, M.lt i N → (condition q).Realize E (ScopedEnv.cons i η)) :
    (same q).Realize E (ScopedEnv.cons N η) := by
  apply upto M (same q) η N
  · apply (same_iff M T V w N r P q M.zero).mpr
    have e : st M.zero = Register.put M (M.mul N w) N T :=
      Loop.base M (prog q) (data M T w N r P)
    rw [e,Reduce.h,Reduce.rows,Register.read_put M _ _ _ _ (reflN M N),
      Register.get_put M _ _ _ hs]
  intro i hi ih
  apply (same_iff M T V w N r P q _).mpr
  exact (preserve M T V w N r P q hr hp ht hs i (hall i hi)).trans
    ((same_iff M T V w N r P q _).mp ih)

abbrev Args := Sort2.str :: Layer.Args
def baseSub : Sub Layer.Args Args := Sub.lift (fun i => .there i)

def allHits (q : ℕ) : OpenFormula Args :=
  .not (Matrix.someBelow (baseSub.natT height) (.not (condition q)))

def equivalence (q : ℕ) : OpenFormula Args :=
  let σ := Sub.pushN (baseSub.natT height) Weighted.Data.same
  .imp (baseSub.propT (premise q)) (.imp (allHits q) (σ.propT (same q)))

include hr in
theorem correct : (equivalence q).Realize E η := by
  intro hx hall
  have h : baseSub.Matches E (η : Context M Args) (data M T w N r P) := ⟨fun _ => rfl,fun _ => rfl⟩
  have ha := (h.realize _).mp hx
  have hP : M.lt M.one P := (succ_le M).mp ha.1
  have hS : M.le (M.len T) (M.mul N w) := ha.2.1
  have hT := (check_iff M T w N r P q).mp ((M.realize_toOpen _ _).mp ha.2.2)
  apply (((Weighted.Data.id_matches M (η : Context M Args)).pushN (baseSub.natT height)).realize _).mpr
  apply exact_chain M T V w N r P q hr hP hT hS
  simp only [allHits,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,not_not] at hall
  exact hall

def statement (q : ℕ) (X Y : LFPStrTerm Γ) (a b p : LFPNumTerm Γ) :=
  ((inputs q X a b p).pushS Y).propT (equivalence q)

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem proof (hΓ : ∀ s ∈ Γ, s = Sort2.str) (X Y : LFPStrTerm Γ) (a b p : LFPNumTerm Γ) :
    Proves PV₁ (sentence (statement q X Y a b p)) := by
  apply FirstOrderProof.Proves.mono _ fragment_subset
  apply lift_proof hΓ
  apply Ground.complete
  intro A ξ
  let R : LFPNumTerm Γ := .mul (literal 2) (literal q)
  have e : R.eval A.toLFPInterp ξ = A.mul (num A 2) (num A q) := by
    simp only [R,LFPNumTerm.eval,literal_spec]
  have h := ((((((Sub.empty_match A ξ).pushS X).pushN p).pushN R).pushN b).pushN a).pushS Y
  apply (h.realize _).mpr
  exact correct A _ _ _ _ _ _ q e

abbrev Five := Sort2.str :: Markers
def formula (q : ℕ) : OpenFormula Five :=
  statement q (.svar (.there .here)) (.svar .here)
    (.len (.svar (.there (.there .here))))
    (.len (.svar (.there (.there (.there .here)))))
    (.len (.svar (.there (.there (.there (.there .here))))))

theorem table_proof : Proves PV₁ (sentence (formula q)) :=
  proof q (by simp [Five,Markers]) _ _ _ _ _

end Value
end SignedReduce

end FeasibleLowerBounds.Internal.Restriction
