module
public import FeasibleLowerBounds.Select
public import Mathlib.Order.Interval.Finset.Nat
public import FeasibleLowerBounds.Coloring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! §2.1. Finite weighted selection with natural-number estimators. All prefixes can be represented by an arbitrary explicit state. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace Selection

structure Game (σ : Type) where
  choices : ℕ → VSet
  weight : ℕ → ℕ → ℕ
  step : ℕ → σ → ℕ → σ
  events : VSet
  estimate : ℕ → ℕ → σ → ℕ
  bad : ℕ → σ → Prop

variable {σ : Type} (g : Game σ)

def score (i : ℕ) (s : σ) := ∑ r ∈ g.events, g.estimate r i s

def budget (N i : ℕ) :=
  ∏ j ∈ Ico i N, ∑ c ∈ g.choices j, g.weight j c

theorem split_budget {N i : ℕ} (h : i < N) :
    budget g N i = (∑ c ∈ g.choices i, g.weight i c) * budget g N (i+1) := by
  unfold budget
  have e : Ico i N = insert i (Ico (i+1) N) := by
    ext j
    simp only [mem_Ico,mem_insert]
    omega
  rw [e,prod_insert]
  simp

def choose (N i : ℕ) (s : σ) :=
  ((ordered (g.choices i)).find? fun c =>
    decide (score g (i+1) (g.step i s c) < budget g N (i+1))).getD 0

def run (N : ℕ) (init : σ) : ℕ → σ
  | 0 => init
  | i+1 =>
    let s := run N init i
    g.step i s (choose g N i s)

variable {g} {N i : ℕ} {s : σ}

theorem pick (hi : i < N) (hs : score g i s < budget g N i)
    (he : ∀ r ∈ g.events, (∑ c ∈ g.choices i, g.weight i c *
      g.estimate r (i+1) (g.step i s c)) ≤ g.estimate r i s) :
    choose g N i s ∈ g.choices i ∧
      score g (i+1) (g.step i s (choose g N i s)) < budget g N (i+1) := by
  have hit : ∃ c ∈ g.choices i, score g (i+1) (g.step i s c) < budget g N (i+1) := by
    by_contra! h
    apply hs.not_ge
    rw [split_budget g hi, sum_mul]
    apply le_trans (sum_le_sum fun c hc => Nat.mul_le_mul_left (g.weight i c) (h c hc))
    unfold score
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_le_sum he
  unfold choose
  cases e : (ordered (g.choices i)).find? _ with
  | none =>
    obtain ⟨c,hc,h⟩ := hit
    have hh := List.find?_eq_none.mp e c (by simpa [ordered] using hc)
    simp [h] at hh
  | some c =>
    exact ⟨by simpa [ordered] using List.mem_of_find?_eq_some e,
      by simpa using List.find?_some e⟩

theorem avoid (I : ℕ → σ → Prop) (h₀ : I 0 s) (hs : score g 0 s < budget g N 0)
    (hstep : ∀ i < N, ∀ s, I i s → ∀ c ∈ g.choices i, I (i+1) (g.step i s c))
    (he : ∀ i < N, ∀ s, I i s → ∀ r ∈ g.events, (∑ c ∈ g.choices i,
      g.weight i c * g.estimate r (i+1) (g.step i s c)) ≤ g.estimate r i s)
    (hend : ∀ s, I N s → ∀ r ∈ g.events, g.bad r s → 1 ≤ g.estimate r N s) :
    I N (run g N s N) ∧ ∀ r ∈ g.events, ¬ g.bad r (run g N s N) := by
  have aux (i : ℕ) (hi : i ≤ N) :
      I i (run g N s i) ∧ score g i (run g N s i) < budget g N i := by
    induction i with
    | zero => exact ⟨h₀,hs⟩
    | succ i ih =>
      obtain ⟨hI,hb⟩ := ih (by omega)
      obtain ⟨hc,hc'⟩ := pick hi hb (he i hi _ hI)
      exact ⟨hstep i hi _ hI _ hc,hc'⟩
  obtain ⟨hI,hb⟩ := aux N le_rfl
  simp [budget] at hb
  refine ⟨hI, fun r hr hbad => ?_⟩
  have hh := (hend _ hI r hr hbad).trans (single_le_sum
    (f := fun r => g.estimate r N (run g N s N)) (fun _ _ => Nat.zero_le _) hr)
  unfold score at hb
  omega

end Selection

end FeasibleLowerBounds.Parity
