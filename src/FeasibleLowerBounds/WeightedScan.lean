module
public import FeasibleLowerBounds.ParityDerivation

/-! Lemma 3.1 in the internal arithmetic. Weights and child estimators are arbitrary number terms with represented caps. The alphabet may be nonstandard. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Weighted
open Partial

theorem local_step (f : LFPNumTerm (.num :: Γ)) (ρ : Context M Γ) (b j : M.Num)
    (h : ∀ i, M.le i j → M.le (val M f ρ i) b) :
    sum M f ρ b (M.add j M.one) = M.add (sum M f ρ b j) (val M f ρ j) := by
  unfold sum
  rw [Loop.transition,update]
  rw [update]
  change M.le (M.add (sum M f ρ b j) (val M f ρ j)) (M.mul b (M.add j M.one))
  rw [M.b6]
  exact addMono M (bounded M f ρ b j fun i hi => h i hi.1) (h j (reflN M j))

variable (w f : LFPNumTerm (.num :: Γ)) (ρ : Context M Γ) (b c n D : M.Num)

theorem weighted_lower
    (hw : ∀ i, M.lt i n → M.le (val M w ρ i) b)
    (hf : ∀ i, M.lt i n → M.le (val M f ρ i) c)
    (hd : ∀ i, M.lt i n → M.le D (val M f ρ i)) :
    M.le (M.mul (sum M w ρ b n) D) (sum M (.mul w f) ρ (M.mul b c) n) := by
  have p := ((Partial.track M w ρ b).mul (Track.const D)).le
    (Partial.track M (.mul w f) ρ (M.mul b c))
  refine Definable.upto M p n ?_ ?_ n (reflN M _)
  · rw [Partial.zero,zeroMul]; exact M.b9 _
  intro i hi ih
  have he := local_step M w ρ b i (fun j hj => hw j (leLt M hj hi))
  have hg := local_step M (.mul w f) ρ (M.mul b c) i (fun j hj =>
    mulMonoBoth M (hw j (leLt M hj hi)) (hf j (leLt M hj hi)))
  rw [he,hg,mulComm M _ D,mulAdd,mulComm M D,mulComm M D]
  exact addMono M ih (mulMonoL M _ (hd i hi))

theorem witness
    (hw : ∀ i, M.lt i n → M.le (val M w ρ i) b)
    (hf : ∀ i, M.lt i n → M.le (val M f ρ i) c)
    (hs : M.lt (sum M (.mul w f) ρ (M.mul b c) n) (M.mul (sum M w ρ b n) D)) :
    ∃ i, M.lt i n ∧ M.lt (val M f ρ i) D := by
  by_contra! h
  have hl := weighted_lower M w f ρ b c n D hw hf fun i hi => by
    by_contra hn
    exact h i hi (notLe M hn)
  exact hs.2 (M.b7 _ _ hs.1 hl)

structure Data (Γ : List Sort2) where
  n : LFPNumTerm Γ
  b : LFPNumTerm Γ
  c : LFPNumTerm Γ
  D : LFPNumTerm Γ
  weight : LFPNumTerm (.num :: Γ)
  score : LFPNumTerm (.num :: Γ)

namespace Data
variable (g : Data Γ)
local notation "E" => M.toLFPInterp

def shift : Sub Γ (.num :: Γ) := Sub.lift (fun v => .there v)
def same : Sub Γ Γ := Sub.lift (fun v => v)

def caps : OpenFormula (.num :: Γ) :=
  .and (.leNum g.weight (shift.natT g.b)) (.leNum g.score (shift.natT g.c))

def low : OpenFormula (.num :: Γ) :=
  .leNum (.add g.score .one) (shift.natT g.D)

def pick : LFPNumTerm Γ :=
  .minNum (.var .here) (skip.propT g.low) (.consNum g.n same.tuple)

def premise : OpenFormula Γ :=
  let W := term g.weight g.b g.n same.tuple
  let H := term (.mul g.weight g.score) (.mul g.b g.c) g.n same.tuple
  .and (.not (Matrix.someBelow g.n (.not g.caps)))
    (.leNum (.add H .one) (.mul W g.D))

def result : OpenFormula Γ :=
  .and (.leNum (.add g.pick .one) g.n) ((Sub.pushN g.pick same).propT g.low)

theorem id_matches : (same (Γ := Γ)).Matches E ρ ρ := ⟨fun _ => rfl,fun _ => rfl⟩

theorem shift_matches (i : M.Num) :
    (shift (Γ := Γ)).Matches E (ScopedEnv.cons i ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩

theorem low_iff (i : M.Num) : g.low.Realize E (ScopedEnv.cons i ρ) ↔
    M.lt (val M g.score ρ i) (g.D.eval E ρ) := by
  simp only [low,OpenFormula.Realize,LFPNumTerm.eval,(shift_matches M ρ i).evalN]
  exact succ_le M

theorem result_iff : g.result.Realize E ρ ↔
    M.lt (g.pick.eval E ρ) (g.n.eval E ρ) ∧ M.lt (val M g.score ρ (g.pick.eval E ρ))
      (g.D.eval E ρ) := by
  simp only [result,OpenFormula.Realize,LFPNumTerm.eval,
    ((id_matches M ρ).pushN g.pick).realize,low_iff,succ_le]

theorem satisfied (h : g.premise.Realize E ρ) :
    ∃ i, M.lt i (g.n.eval E ρ) ∧ g.low.Realize E (ScopedEnv.cons i ρ) := by
  simp only [premise,OpenFormula.Realize,Matrix.someBelow_iff,term_spec,
    LFPNumTerm.eval,(id_matches M ρ).tuple,succ_le] at h
  have hh (i : M.Num) (hi : M.lt i (g.n.eval E ρ)) :
      M.le (val M g.weight ρ i) (g.b.eval E ρ) ∧ M.le (val M g.score ρ i) (g.c.eval E ρ) := by
    have ht : g.caps.Realize E (ScopedEnv.cons i ρ) := by
      by_contra hn
      exact h.1 ⟨i,hi,hn⟩
    simp only [caps,OpenFormula.Realize,(shift_matches M ρ i).evalN] at ht
    exact ht
  obtain ⟨i,hi,hv⟩ := witness M g.weight g.score ρ _ _ _ _
    (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2) h.2
  exact ⟨i,hi,(low_iff M ρ g i).mpr hv⟩

theorem choose (h : g.premise.Realize E ρ) : g.result.Realize E ρ := by
  obtain ⟨i,hi,hv⟩ := satisfied M ρ g h
  let n := g.n.eval E ρ
  let η : Context M (.num :: Γ) := ScopedEnv.cons n ρ
  have hs (j : M.Num) :
      (skip.propT g.low).Realize E (ScopedEnv.cons j η) ↔
      g.low.Realize E (ScopedEnv.cons j ρ) := by
    have hh : (Sub.lift (fun v => .there (.there v)) : Sub Γ (.num :: .num :: Γ)).Matches
        E (ScopedEnv.cons j η) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
    exact (hh.pushN (.var .here)).realize _
  obtain ⟨hl,hw⟩ := Digit.found M (.var .here) (skip.propT g.low) η (i := i) hi ((hs i).mpr hv)
  rw [result_iff]
  simp only [pick,LFPNumTerm.eval,TermEnv.eval,(id_matches M ρ).tuple]
  exact ⟨hl,(low_iff M ρ g _).mp ((hs _).mp hw)⟩

def claim : OpenFormula Γ := .imp g.premise g.result

theorem ground (g : Data Γ) : Ground.Provable g.claim :=
  Ground.complete fun M ρ => choose M ρ g

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem proof (g : Data Γ) (hΓ : ∀ s ∈ Γ, s = Sort2.str) : Proves PV₁ (sentence g.claim) :=
  (lift_proof hΓ g.ground).mono fragment_subset

end Data

end Weighted

end FeasibleLowerBounds.Internal.Restriction
