module
public import FeasibleLowerBounds.BlockPotential

/-! Sum a candidate's row costs before comparing candidates. The set of eligible columns and both dimensions can be nonstandard. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Sparse
open Partial

theorem counts (X : M.Str) : Track M (Count.total M X) :=
  ⟨[.str],Count.on M X,Count.term (.svar (.there .here)) (.var .here),fun _ => rfl⟩

def gated (X : LFPStrTerm Γ) (i v : LFPNumTerm Γ) : LFPNumTerm Γ :=
  .len (Branch.cond (.bit X i) (Partial.ones v) (Partial.ones .zero))

local notation "E" => M.toLFPInterp

theorem gated_hit (X : LFPStrTerm Γ) (i v : LFPNumTerm Γ) (ρ : Context M Γ)
    (h : M.bit (X.eval E ρ) (i.eval E ρ)) :
    (gated X i v).eval E ρ = v.eval E ρ := by
  rw [gated,LFPNumTerm.eval,Branch.cond_yes M (.bit X i) ρ _ _ h,Partial.length_ones]

theorem gated_miss (X : LFPStrTerm Γ) (i v : LFPNumTerm Γ) (ρ : Context M Γ)
    (h : ¬M.bit (X.eval E ρ) (i.eval E ρ)) :
    (gated X i v).eval E ρ = M.zero := by
  rw [gated,LFPNumTerm.eval,Branch.cond_no M (.bit X i) ρ _ _ h,Partial.length_ones]
  rfl

namespace Grid
variable (f : LFPNumTerm (.num :: .num :: Γ)) (ρ : Context M Γ)
    (X : M.Str) (c N n : M.Num)

abbrev Args (Γ : List Sort2) := Sort2.num :: .num :: .str :: Γ
def env (j : M.Num) : Context M (Args Γ) := ScopedEnv.cons j (ScopedEnv.cons c (ScopedEnv.cons X ρ))

def column : LFPNumTerm (.num :: Args Γ) :=
  let σ : Sub (.num :: Γ) (.num :: Args Γ) :=
    Sub.pushN (.var .here) (Sub.lift (fun v => .there (.there (.there (.there v)))))
  gated (.svar (.there (.there (.there .here)))) (.var .here)
    (Partial.term f (.var (.there (.there .here))) (.var (.there .here)) σ.tuple)

def sub (j i : M.Num) := sum M f (ScopedEnv.cons i ρ) c j
def mass (j : M.Num) := sum M (column f) (env M ρ X c j) (M.mul c N)

local notation "G" => column f
local notation "V" => env M ρ X c
local notation "A" => mass M f ρ X c N

theorem onCol (j i : M.Num) (h : M.bit X i) :
    val M G (V j) i = sub M f ρ c j i := by
  let σ : Sub (.num :: Γ) (.num :: Args Γ) :=
    Sub.pushN (.var .here) (Sub.lift (fun v => .there (.there (.there (.there v)))))
  have hs : σ.Matches E (ScopedEnv.cons i (V j)) (ScopedEnv.cons i ρ) :=
    ⟨fun v => by cases v <;> rfl,fun v => by cases v; rfl⟩
  simp only [val,column]
  rw [gated_hit,Partial.term_spec,hs.tuple]
  · rfl
  exact h

theorem offCol (j i : M.Num) (h : ¬M.bit X i) : val M G (V j) i = M.zero := by
  simp only [val,column]
  apply gated_miss; exact h

theorem track_mass : Track M (fun j => A j n) := by
  let σ : Sub (Args Γ) (.num :: .num :: .num :: .num :: .str :: Γ) :=
    Sub.pushN (.var .here) (Sub.lift fun v => .there (.there (.there v)))
  let η := ScopedEnv.cons (i := Sort2.num) n
    (ScopedEnv.cons (i := Sort2.num) (M.mul c N) (ScopedEnv.cons (i := Sort2.num) c
      (ScopedEnv.cons (i := Sort2.str) X ρ)))
  refine ⟨_,η,Partial.term G (.var (.there (.there .here))) (.var (.there .here)) σ.tuple,?_⟩
  intro j
  have h : σ.Matches E (ScopedEnv.cons j η) (V j) := by
    exact ⟨fun i => by cases i <;> rfl,fun i => by cases i; rfl⟩
  rw [Partial.term_spec,h.tuple]
  rfl

variable (hf : ∀ i j, M.le (val M f (ScopedEnv.cons i ρ) j) c)

include hf in
theorem small {j : M.Num} (hj : M.le j N) (i : M.Num) :
    M.le (val M G (V j) i) (M.mul c N) := by
  by_cases hi : M.bit X i
  · rw [onCol M f ρ X c j i hi]
    exact M.le_trans (bounded M f _ c j (fun k _ => hf i k)) (mulMonoL M c hj)
  rw [offCol M f ρ X c j i hi]
  exact M.b9 _

include hf in
theorem increment {j : M.Num} (hj : M.lt j N) (Y : M.Str) (p q : M.Num)
    (hm : ∀ i, M.lt i n → M.bit X i → ¬M.bit Y i →
      M.le (val M f (ScopedEnv.cons i ρ) j) p)
    (hh : ∀ i, M.lt i n → M.bit X i → M.bit Y i →
      M.le (val M f (ScopedEnv.cons i ρ) j) (M.add p q)) :
    M.le (A (M.add j M.one) n)
      (M.add (M.add (A j n) (M.mul p (Count.total M X n))) (M.mul q (Count.total M Y n))) := by
  let x := Partial.track M G (V j) (M.mul c N)
  let y := Partial.track M G (V (M.add j M.one)) (M.mul c N)
  have tr := y.le ((x.add ((Track.const p).mul (counts M X))).add ((Track.const q).mul (counts M Y)))
  change M.le (sum M G _ _ _) _
  refine Definable.upto M tr n ?_ ?_ n (reflN M _)
  · rw [Partial.zero]; exact M.b9 _
  intro i hi ih
  rw [Partial.succ M G _ _ i (small M f ρ X c N hf ((succ_le M).mpr hj)),
    Partial.succ M G _ _ i (small M f ρ X c N hf hj.1)]
  by_cases hx : M.bit X i
  · rw [onCol M f ρ X c _ i hx,onCol M f ρ X c _ i hx,sub,sub,
      Partial.succ M f _ _ _ (hf i),Count.hit M hx,M.b6]
    have h := addMonoR M ih (sub M f ρ c j i)
    rw [swapAdd M _ _ (sub ..),swapAdd M _ _ (sub ..)] at h
    rw [← addAssoc,← addAssoc M _ _ p]
    by_cases hy : M.bit Y i
    · rw [Count.hit M hy,M.b6,← addAssoc M _ _ q,swapAdd M _ p,addAssoc M _ p]
      exact addMono M h (hh i hi hx hy)
    rw [Count.miss M hy,swapAdd M _ p]
    exact addMono M h (hm i hi hx hy)
  rw [offCol M f ρ X c _ i hx,offCol M f ρ X c _ i hx,M.b3,M.b3,Count.miss M hx]
  exact M.le_trans ih (addMono M (reflN M _) (mulMonoL M q (Count.rise M Y i)))


theorem empty : A M.zero n = M.zero := by
  have h := Partial.track M G (V M.zero) (M.mul c N)
  have e (i) : val M G (V M.zero) i = M.zero := by
    by_cases hi : M.bit X i
    · rw [onCol M f ρ X c M.zero i hi,sub,Partial.zero]
    exact offCol _ _ _ _ _ _ _ hi
  refine Definable.upto M (h.eq (Track.const M.zero)) n (Partial.zero ..) ?_ n (reflN _ _)
  intro i _ ih
  rw [Partial.succ M _ _ _ _ (by intro j; rw [e]; exact M.b9 _),e,M.b3,ih]

structure Charges (M : VPVModel.{u}) (X : M.Str) (n p : M.Num) (F : M.Num → M.Num) : Prop where
  split : ∃ (Y : M.Str) (a d : M.Num),
    M.le (M.add (M.mul a (Count.total M X n)) (M.mul d (Count.total M Y n)))
      (M.mul (Count.total M X n) p) ∧
    (∀ i, M.lt i n → M.bit X i → ¬M.bit Y i → M.le (F i) a) ∧
    (∀ i, M.lt i n → M.bit X i → M.bit Y i → M.le (F i) (M.add a d))

include hf in
theorem average {Δ : List Sort2} (g : LFPNumTerm (.num :: Δ)) (η : Context M Δ)
    (hg : ∀ j, M.le (val M g η j) c)
    (hh : ∀ j, M.lt j N → Charges M X n (val M g η j)
      (fun i => val M f (ScopedEnv.cons i ρ) j)) :
    M.le (A N n) (M.mul (Count.total M X n) (sum M g η c N)) := by
  have h := (track_mass M f ρ X c N n).le
    ((Track.const (Count.total M X n)).mul (Partial.track M g η c))
  refine Definable.upto M h N ?_ ?_ N (reflN _ _)
  · rw [empty]; exact M.b9 _
  intro j hj ih
  obtain ⟨Y,p,q,hb,hm,ht⟩ := (hh j hj).split
  rw [Partial.succ M g η c j hg,mulAdd]
  apply M.le_trans (increment M f ρ X c N n hf hj Y p q hm ht)
  rw [addAssoc]
  exact addMono M ih hb

include hf in
theorem find {D : M.Num} (hl : M.lt (A N n) (M.mul (Count.total M X n) D)) :
    ∃ i, M.lt i n ∧ M.bit X i ∧ M.lt (sub M f ρ c N i) D := by
  by_contra! hn
  have tr := ((counts M X).mul (Track.const D)).le (Partial.track M G (V N) (M.mul c N))
  suffices h : M.le (M.mul (Count.total M X n) D) (A N n) from hl.2 (M.b7 _ _ hl.1 h)
  refine Definable.upto M tr n ?_ ?_ n (reflN _ _)
  · rw [Count.zero,zeroMul]; exact M.b9 _
  intro i hi ih
  rw [Partial.succ M G _ _ i (small M f ρ X c N hf (reflN _ _))]
  by_cases hx : M.bit X i
  · rw [Count.hit M hx,succMul,onCol M f ρ X c _ i hx]
    exact addMono M ih (by by_contra h; exact hn i hi hx (notLe M h))
  rw [Count.miss M hx]
  exact M.le_trans ih (M.b8 _ _)

end Grid
end Sparse


end FeasibleLowerBounds.Internal.Restriction
