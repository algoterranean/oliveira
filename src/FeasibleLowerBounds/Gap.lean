module
public import FeasibleLowerBounds.Average

/-! Subtraction on ordered arguments and lookup of powers of the palette size up to a fixed standard exponent. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})
namespace Gap
open Count

def term (n a : LFPNumTerm Γ) :=
  Count.term (diffTerm n (Partial.ones n) (Partial.ones a)) n

def gap (n a : M.Num) := total M (remaining M n (allOnes M a)) n

theorem term_spec (n a : LFPNumTerm Γ) (ρ : Context M Γ) :
    (term n a).eval M.toLFPInterp ρ =
      gap M (n.eval M.toLFPInterp ρ) (a.eval M.toLFPInterp ρ) := rfl

theorem all_count {a n : M.Num} (h : M.le a n) : total M (allOnes M a) n = a := by
  apply M.b7
  · by_contra hn
    obtain ⟨i,_,hb,he⟩ := index_surj M (Descent.notLe M hn)
    have hl : M.len (allOnes M a) = a := Partial.length_ones M (.var .here) (num1 M a)
    have hi := M.l1 _ _ hb
    rw [hl] at hi
    exact (leLt M (bounded M (allOnes M a) i) hi).2 he
  have he := prefix_le M (allOnes M a) h
  rwa [full M a (allOnes M a) (all_bits M a)] at he

theorem equation {n a : M.Num} (h : M.le a n) : M.add a (gap M n a) = n := by
  have h₀ := complement M n (allOnes M a)
  rwa [all_count M h] at h₀

theorem self (n : M.Num) : gap M n n = M.zero :=
  addCancelL M ((equation M (reflN M n)).trans (M.b3 _).symm)

theorem zero (n : M.Num) : gap M n M.zero = n :=
  (zeroAdd M _).symm.trans (equation M (M.b9 n))

theorem antitone {n a b : M.Num} (h : M.le a b) (hb : M.le b n) :
    M.le (gap M n b) (gap M n a) := by
  apply cancelLeL M (a := a)
  rw [equation M (M.le_trans h hb)]
  apply M.le_trans (addMonoR M h _)
  rw [equation M hb]
  exact reflN _ _

end Gap

namespace Product
open Small Descent
variable (r : M.Num) (q : ℕ)

theorem fixed (h : M.le M.one r) (i : ℕ) (hi : i ≤ q) :
    power M (pow M r q) r (num M i) = pow M r i := by
  induction i with
  | zero => exact power_zero
  | succ i ih =>
    have he := ih (by omega)
    rw [Small.succ,power,succ]
    · exact congrArg (fun a => M.mul a r) he
    change M.le (M.mul (power M (pow M r q) r (num M i)) r) (pow M r q)
    rw [he]
    exact pow_mono M h hi

theorem fixed_fits (h : M.le M.one r) : Fits M (pow M r q) r (num M q) := by
  refine ⟨pow_mono M h (Nat.zero_le q),fun i hi => ?_⟩
  obtain ⟨j,hj,rfl⟩ := below M hi.1
  have hq : j+1 ≤ q := (le_iff M).mp ((succ_le M).mpr hi)
  rw [fixed M r q h j hj]
  exact pow_mono M h hq

end Product

end Internal
end FeasibleLowerBounds
