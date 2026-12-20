module
public import FeasibleLowerBounds.BlockChoice

/-! The sparse selector as a bounded recursion term. Its invariant records the exact number and the rank of every retained position. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Sparse
open Count Weighted.Data
def top : L2NumTerm Stage := .var (.there (.there .here))
def pickTest (t : ℕ) : OpenFormula Trial :=
  let σ := Weighted.Data.shift (Γ := Stage)
  .and (.bit (σ.strT block) (.var .here))
    (.leNum (.add (next.natT (scoreTerm t)) .one) (powTerm (σ.natT base) t))

def loop (t : ℕ) : Loop Args where
  init := Partial.ones .zero
  step := Flip.put length saved (.minNum top (pickTest t) Weighted.Data.same.tuple)
  cap := .var (.there .here)

def inPast : OpenFormula Stage :=
  let σ := Weighted.Data.shift (Γ := Stage)
  .not (Matrix.someBelow length (.and (.bit (σ.strT saved) (.var .here))
    (.not (.bit (σ.strT (past length base index active)) (.var .here)))))

def once : OpenFormula Stage :=
  let σ := Weighted.Data.shift (Γ := Stage)
  let τ := args (σ.natT length) (σ.natT base) (σ.natT height) (.var .here)
    (σ.strT active) (σ.strT table) (σ.strT saved)
  .not (Matrix.someBelow index (.not (.eqNum
    (card (σ.natT length) (τ.strT block) (σ.strT saved)) .one)))

def ok (t : ℕ) : OpenFormula Stage :=
  .and (.eqNum (Count.term saved length) index)
    (.and inPast (.and once (.leNum (.add (scoreTerm t) .one) (powTerm base t))))

variable (n b N : M.Num) (A T : M.Str) (t : ℕ) (i : M.Num) (Y : M.Str)
local notation "E" => M.toLFPInterp
local notation "η" => stage M n b N A T i Y
local notation "D" => data M n b N A T
local notation "S" => score M n b N A T t

def pick := M.minNumVal top (pickTest t) η
def valid := total M Y n = i ∧ contained M n b A i Y ∧
    (∀ k, M.lt k i → overlap M n (current M n A b k) Y = M.one) ∧ M.lt (S i Y) (pow M b t)

theorem pick_iff (v : M.Num) : (pickTest t).Realize E (ScopedEnv.cons v η) ↔
    M.bit (current M n A b i) v ∧
    M.lt (S (M.add i M.one) (Petal.extend M Y n v)) (pow M b t) := by
  have e := next_env M n b N A T i Y v
  simp only [pickTest,OpenFormula.Realize,LFPNumTerm.eval,e.evalN,score_eval,powTerm_spec,succ_le]
  rfl

theorem ok_iff : (ok t).Realize E η ↔ valid M n b N A T t i Y := by
  simp only [ok,OpenFormula.Realize,LFPNumTerm.eval,Count.term_spec,score_eval,powTerm_spec,
    inPast,once,Matrix.someBelow_iff,not_exists,not_and,not_not,succ_le]
  rfl

theorem loop_update :
    (loop t).update M D i Y = Petal.extend M Y n (pick M n b N A T t i Y) := by
  have e := (id_matches M η).tuple
  simp only [Loop.update,loop,Flip.put,LFPStrTerm.eval,TermEnv.eval,LFPNumTerm.eval]
  change Petal.extend M Y n (M.minNumVal top (pickTest t) (Weighted.Data.same.tuple.eval E η)) = _
  rw [e]
  rfl

theorem valid_iff : Loop.holds M (Reduce.asBounded (ok t)) D i Y ↔
    valid M n b N A T t i Y :=
  (Branch.flag_iff M (ok t) η).trans (ok_iff M n b N A T t i Y)

variable {n b N A T t i Y}

theorem grow (hb : M.le M.one b) (ha : M.le (M.mul b b) (total M A n))
    (hi : M.lt i b) (hy : valid M n b N A T t i Y) :
    let Z := (loop t).update M (data M n b N A T) i Y
    M.le (M.len Z) n ∧ valid M n b N A T t (M.add i M.one) Z := by
  obtain ⟨v,hv,hx,hs⟩ := choose M n b N A T t i Y hb ha hi hy.2.1 hy.2.2.2
  have h := Digit.found M top (pickTest t) (stage M n b N A T i Y) (i := v)
    hv ((pick_iff M _ _ _ _ _ _ _ _ v).mpr ⟨hx,hs⟩)
  let a := pick M n b N A T t i Y
  obtain ⟨hc,hs'⟩ := (pick_iff M n b N A T t i Y a).mp h.2
  obtain ⟨ha',hin,hout⟩ := (current_iff ..).mp hc
  have hoff : ¬M.bit Y a := fun e => hout (hy.2.1 _ ha' e)
  simp only [loop_update]
  refine ⟨leFromBits M (fun _ he => ((Petal.extend_iff ..).mp he).1),?_,?_,?_,hs'⟩
  · rw [Count.extend M ha' hoff,hy.1]
  · intro j hj he
    rcases ((Petal.extend_iff ..).mp he).2 with he|he
    · exact earlier M _ _ _ (succN M i).1 (hy.2.1 j hj he)
    exact he.symm ▸ hin
  intro k hk
  by_cases he : k = i
  · subst k
    rw [overlap_extend M n ha' hoff hc]
    have hx : overlap M n (current M n A b i) Y = M.zero := by
      apply Count.no_hits
      intro j hj h
      obtain ⟨_,he,hm⟩ := (Count.and_iff ..).mp h
      exact ((current_iff ..).mp he).2.2 (hy.2.1 _ hj hm)
    rw [hx,zeroAdd]
  have hl : M.lt k i := ⟨(M.b11 _ _).mpr hk,he⟩
  have hn : ¬M.bit (current M n A b k) a := fun hm =>
    hout (earlier M _ _ _ ((succ_le M).mpr hl) ((current_iff ..).mp hm).2.1)
  rw [overlap_skip M n _ hn]
  exact hy.2.2.1 k hl

def GoodTable (n N B : M.Num) (T : M.Str) :=
  ∀ j, M.lt j N → M.le (Link.width M T n j) B

variable {B : M.Num}

theorem start (hb : M.le M.one b) (ha : M.le (M.mul b b) (total M A n))
    (ht : GoodTable M n N B T) (hs : M.lt (M.mul N (pow M B t)) (pow M b t)) :
    valid M n b N A T t M.zero (Count.empty M) := by
  refine ⟨no_hits M fun i _ => empty_bits M i,fun i _ h => (empty_bits M i h).elim,
    fun k hk => (ltZero M k hk).elim,?_⟩
  have hbn := M.le_trans (mulLower M hb b) (M.le_trans ha (Count.bounded M _ _))
  rw [mulComm M N] at hs
  apply leLt M _ hs
  apply Partial.upper
  · intro j
    rw [cost_eval]
    exact bound_price M _ _ _ _ _ _ _ hbn
  intro j hj
  have he : overlap M n (Link.row M T n j) (Count.empty M) = M.zero :=
    no_hits M fun i _ h => empty_bits M i ((and_iff ..).mp h).2.2
  rw [cost_eval,price,he,initial]
  exact powMono M (M.le_trans (overlap_le M _ _ _) (ht j hj)) t

def run (n b N : M.Num) (A T : M.Str) (t : ℕ) := (loop t).value M (data M n b N A T) b

theorem invariant (hb : M.le M.one b) (ha : M.le (M.mul b b) (total M A n))
    (ht : GoodTable M n N B T) (hs : M.lt (M.mul N (pow M B t)) (pow M b t)) :
    valid M n b N A T t b (run M n b N A T t) := by
  apply (valid_iff M _ _ _ _ _ _ _ _).mp
  apply (loop t).verify M (Reduce.asBounded (ok t)) (data M n b N A T)
  · exact (valid_iff M _ _ _ _ _ _ _ _).mpr (start M hb ha ht hs)
  intro k hk Z hz
  obtain ⟨hw,hg⟩ := grow M hb ha hk ((valid_iff M n b N A T t k Z).mp hz)
  exact ⟨hw,(valid_iff M _ _ _ _ _ _ _ _).mpr hg⟩


def SparseSet (n b N : M.Num) (A T : M.Str) (t : ℕ) (R : M.Str) :=
  total M R n = b ∧ contained M n b A b R ∧
  (∀ k, M.lt k b → overlap M n (current M n A b k) R = M.one) ∧
  ∀ j, M.lt j N → M.lt (overlap M n (Link.row M T n j) R) (num M t)

theorem select (hb : M.le M.one b) (ha : M.le (M.mul b b) (total M A n))
    (ht : GoodTable M n N B T) (hs : M.lt (M.mul N (pow M B t)) (pow M b t)) :
    SparseSet M n b N A T t (run M n b N A T t) := by
  obtain ⟨hc,hi,ho,hl⟩ := invariant M hb ha ht hs
  have hbn := M.le_trans (mulLower M hb b) (M.le_trans ha (Count.bounded M _ _))
  exact ⟨hc,hi,ho,fun j hj => price_small M _ _ _ _ _ _ _ _ hbn hl hj⟩


end Sparse


end FeasibleLowerBounds.Internal.Restriction
