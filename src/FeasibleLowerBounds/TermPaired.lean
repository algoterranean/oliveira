module
public import FeasibleLowerBounds.TermIndex

/-! Match environments under the tagged-index representation. Least witnesses are compared by their minimality equations. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime.Agreement
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal FeasibleLowerBounds.Internal.Word FeasibleLowerBounds.Internal.Word.Bootstrap
open FeasibleLowerBounds.Internal.Restriction
open BinaryWord (unary usize)
noncomputable section
variable {Γ Δ : List Sort2}
local notation "E" => B.toLFPInterp

structure Paired (η : Context B Γ) (ρ : Data Γ) : Prop where
  nums : ∀ i : ScopedVar Γ .num, idx (η i) = ρ i
  strs : ∀ i : ScopedVar Γ .str, (η i : B.Str) = ρ i

variable {η : Context B Γ} {ρ : Data Γ}

theorem Paired.num (h : Paired η ρ) {i : B.Num} {j : ℕ} (e : idx i = j) :
    Paired (Γ := .num :: Γ) (ScopedEnv.cons i η) (ScopedEnv.cons j ρ) := by
  constructor
  · intro k
    cases k with
    | here => exact e
    | there k => exact h.nums k
  intro k
  cases k with
  | there k => exact h.strs k

theorem Paired.str (h : Paired η ρ) {x : B.Str} {y : ℕ} (e : x = y) :
    Paired (Γ := .str :: Γ) (ScopedEnv.cons x η) (ScopedEnv.cons y ρ) := by
  constructor
  · intro k
    cases k with
    | there k => exact h.nums k
  intro k
  cases k with
  | here => exact e
  | there k => exact h.strs k

theorem bound (h : Paired η ρ) (t : L2NumTerm Γ) :
    idx (t.eval E η) = t.eval interp ρ := by
  induction t with
  | var i => exact h.nums i
  | zero => exact zero
  | one => exact one
  | add _ _ ha hb => exact (add ..).trans (congrArg₂ Nat.add ha hb)
  | mul _ _ ha hb => exact (mul ..).trans (congrArg₂ Nat.mul ha hb)
  | len i => exact (len _).trans (congrArg Nat.size (h.strs i))

theorem diff_index (x y : ℕ) : idx (B.fSE x y) = Std.fSE x y := by
  have e (i : B.Num) : B.bit x i ↔ Std.bit x (idx i) := bit x i
  have f (i : B.Num) : B.bit y i ↔ Std.bit y (idx i) := bit y i
  rcases Nat.lt_trichotomy (idx (B.fSE x y)) (Std.fSE x y) with h|h|h
  · have hl : idx (B.fSE x y) < idx (B.len x) := by
      rw [len]; exact Nat.lt_of_lt_of_le h (Std.fSE_le x y)
    exact False.elim (B.fSE_diff x y ((lt ..).mpr hl)
      ((e _).trans ((Std.fSE_minimal x y _ ((std_lt ..).mpr h)).trans (f _).symm)))
  · exact h
  have hl := Nat.lt_of_lt_of_le h ((le ..).mp (B.fSE_le x y))
  rw [len] at hl
  have hg := B.fSE_minimal x y (atN (Std.fSE x y)) ((lt ..).mpr (by erw [index]; exact h))
  exact False.elim (Std.fSE_diff x y ((std_lt ..).mpr hl)
    ((entry ..).symm.trans (hg.trans (entry ..))))

def NRel (t : LFPNumTerm Γ) := ∀ {η : Context B Γ} {ρ : Data Γ}, Paired η ρ →
  idx (t.eval E η) = t.eval interp ρ
def SRel (t : LFPStrTerm Γ) := ∀ {η : Context B Γ} {ρ : Data Γ}, Paired η ρ →
  t.eval E η = t.eval interp ρ
def FRel (p : OpenFormula Γ) := ∀ {η : Context B Γ} {ρ : Data Γ}, Paired η ρ →
  (p.Realize E η ↔ p.Realize interp ρ)
def TRel (ts : TermEnv Γ Δ) := ∀ {η : Context B Γ} {ρ : Data Γ}, Paired η ρ →
  Paired (ts.eval E η) (ts.eval interp ρ)

theorem first (h : Paired η ρ) (t : L2NumTerm Γ) (p : OpenFormula (.num :: Γ)) (hp : FRel p) :
    idx (B.minNumVal t p η) = Std.minNumVal t p ρ := by
  rcases Nat.lt_trichotomy (idx (B.minNumVal t p η)) (Std.minNumVal t p ρ) with he|he|he
  · have hl : idx (B.minNumVal t p η) < idx (t.eval E η) := by
      rw [bound h]; exact Nat.lt_of_lt_of_le he (Std.minNum_le t p ρ)
    exact False.elim (Std.minNum_minimal t p ρ _ ((std_lt ..).mpr he)
      ((hp (h.num rfl)).mp (B.minNum_sat t p η ((lt ..).mpr hl))))
  · exact he
  have hl := Nat.lt_of_lt_of_le he ((le ..).mp (B.minNum_le t p η))
  rw [bound h] at hl
  exact False.elim (B.minNum_minimal t p η (atN (Std.minNumVal t p ρ))
    ((lt ..).mpr (by erw [index]; exact he))
    ((hp (h.num (index _))).mpr (Std.minNum_sat t p ρ ((std_lt ..).mpr hl))))

end
end FeasibleLowerBounds.TermTime.Agreement
