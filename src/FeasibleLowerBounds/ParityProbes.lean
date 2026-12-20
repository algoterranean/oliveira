module
public import FeasibleLowerBounds.ResidueFlip

/-! Produce q explicit completions of the supplied partial assignment. All changed coordinates are active and outside the supplied output support. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Flip

def mask : OpenFormula [.num,.num,.str,.str] :=
  .and (.bit (.svar (.there (.there .here))) (.var .here))
    (.not (.bit (.svar (.there (.there (.there .here)))) (.var .here)))

def minusTerm (N : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) :=
  LFPStrTerm.compStr (.var .here) mask (.consNum N (.consStr X (.consStr Y .nil)))

def minus (n : M.Num) (x y : M.Str) :=
  M.compStrVal (.var .here) mask (ScopedEnv.cons n (ScopedEnv.cons x (Count.on M y)))

theorem minus_iff (n : M.Num) (x y : M.Str) (i : M.Num) :
    M.bit (minus M n x y) i ↔ M.lt i n ∧ M.bit x i ∧ ¬ M.bit y i := M.compStr_bit _ _ _ _

def put (N : LFPNumTerm Γ) (X : LFPStrTerm Γ) (I : LFPNumTerm Γ) :=
  LFPStrTerm.compStr (.var .here) Petal.insertTest (.consNum N (.consNum I (.consStr X .nil)))

def fresh (n : M.Num) (A S : M.Str) := Count.first M (minus M n A S) n

theorem found {n : M.Num} {A S : M.Str} (h : M.lt (Count.total M S n) (Count.total M A n)) :
    M.lt (fresh M n A S) n ∧ M.bit A (fresh M n A S) ∧ ¬ M.bit S (fresh M n A S) := by
  have hn : Count.total M (minus M n A S) n ≠ M.zero := by
    intro hz
    have he : M.le (Count.total M A n) (Count.total M S n) := by
      apply Count.mono
      intro i hi hm
      by_contra hs
      exact (Count.zero_iff M _ _).mp hz i hi ((minus_iff ..).mpr ⟨hi,hm,hs⟩)
    exact h.2 (M.b7 _ _ h.1 he)
  exact (minus_iff ..).mp (Count.first_hit M ((Count.positive_iff M _ _).mp hn))

variable (n : M.Num) (A S X : M.Str)

def marked : ℕ → M.Str
  | 0 => S
  | j+1 =>
    let K := marked j
    Petal.extend M K n (fresh M n A K)

def probe : ℕ → M.Str
  | 0 => minus M n X A
  | j+1 => Petal.extend M (probe j) n (fresh M n A (marked M n A S j))

def markedTerm (N : LFPNumTerm Γ) (U W : LFPStrTerm Γ) : ℕ → LFPStrTerm Γ
  | 0 => W
  | j+1 =>
    let K := markedTerm N U W j
    put N K (Count.firstTerm (minusTerm N U K) N)

def probeTerm (N : LFPNumTerm Γ) (U W Y : LFPStrTerm Γ) : ℕ → LFPStrTerm Γ
  | 0 => minusTerm N Y U
  | j+1 => put N (probeTerm N U W Y j)
      (Count.firstTerm (minusTerm N U (markedTerm N U W j)) N)

local notation "E" => M.toLFPInterp
variable (N : LFPNumTerm Γ) (U W Y : LFPStrTerm Γ) (ρ : Context M Γ)

theorem marked_eval (j : ℕ) :
    (markedTerm N U W j).eval E ρ = marked M (N.eval E ρ) (U.eval E ρ) (W.eval E ρ) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact congrArg (fun K => Petal.extend M K (N.eval E ρ)
      (fresh M (N.eval E ρ) (U.eval E ρ) K)) ih

theorem probe_eval (j : ℕ) :
    (probeTerm N U W Y j).eval E ρ =
      probe M (N.eval E ρ) (U.eval E ρ) (W.eval E ρ) (Y.eval E ρ) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact congrArg₂ (fun x K => Petal.extend M x (N.eval E ρ)
      (fresh M (N.eval E ρ) (U.eval E ρ) K)) ih (marked_eval M N U W ρ j)

local notation "K" => marked M n A S
local notation "V" => probe M n A S X

structure Good (j : ℕ) : Prop where
  used : Count.total M (K j) n = M.add (Count.total M S n) (num M j)
  count : Count.total M (V j) n = M.add (Count.total M (V 0) n) (num M j)
  cover : ∀ i, M.lt i n → M.bit S i → M.bit (K j) i
  seen : ∀ i, M.lt i n → M.bit A i → M.bit (V j) i → M.bit (K j) i
  width : M.le (M.len (V j)) n
  same : ∀ i, M.lt i n → (¬ M.bit A i ∨ M.bit S i) → (M.bit (V j) i ↔ M.bit (V 0) i)

theorem probes (j : ℕ) (h : M.le (M.add (Count.total M S n) (num M j)) (Count.total M A n)) :
    Good M n A S X j := by
  induction j with
  | zero =>
    refine ⟨(M.b3 _).symm,(M.b3 _).symm,fun _ _ h => h,?_,?_,fun _ _ _ => Iff.rfl⟩
    · intro i _ ha hv
      exact (((minus_iff ..).mp hv).2.2 ha).elim
    · exact leFromBits M fun _ hv => ((minus_iff ..).mp hv).1
  | succ j ih =>
    rw [Small.succ,← addAssoc,succ_le] at h
    have g := ih h.1
    rw [← g.used] at h
    let v := fresh M n A (K j)
    obtain ⟨hi,ha,hk⟩ := found M h
    have hv : ¬ M.bit (V j) v := fun he => hk (g.seen _ hi ha he)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [marked,Count.extend M hi hk,g.used,Small.succ,addAssoc]
    · rw [probe.eq_2,Count.extend M hi hv,g.count,Small.succ,addAssoc]
    · intro i hle hs
      exact (Petal.extend_iff ..).mpr ⟨hle,.inl (g.cover i hle hs)⟩
    · intro i hle hx hy
      exact (Petal.extend_iff ..).mpr
        ⟨hle,((Petal.extend_iff ..).mp hy).2.imp_left (g.seen i hle hx)⟩
    · exact leFromBits M fun _ hb => ((Petal.extend_iff ..).mp hb).1
    · intro i hle hs
      have hn : i ≠ v := by
        rintro rfl
        exact hs.elim (fun h => h ha) (fun h => hk (g.cover _ hle h))
      exact (Petal.extend_iff ..).trans ((and_iff_right hle).trans
        ((or_iff_left hn).trans (g.same i hle hs)))

end Flip

end FeasibleLowerBounds.Internal.Restriction
