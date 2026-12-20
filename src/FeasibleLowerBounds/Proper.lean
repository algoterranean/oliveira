module
public import FeasibleLowerBounds.Selection

/-! A proper core follows from the violation and the absence of duplicate rows. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

namespace Count

theorem strict {X Y : M.Str} {n j : M.Num} (h : ∀ i, M.lt i n → M.bit X i → M.bit Y i)
    (hj : M.lt j n) (hx : ¬ M.bit X j) (hy : M.bit Y j) :
    M.lt (total M X n) (total M Y n) := by
  apply (succ_le M).mp
  rw [← extend M hj hx]
  apply mono M
  intro i hi he
  rcases ((Petal.extend_iff _ _ _ _ _).mp he).2 with he|rfl
  · exact h i hi he
  · exact hy

theorem same {X Y : M.Str} {n : M.Num} (h : ∀ i, M.lt i n → M.bit X i → M.bit Y i)
    (he : total M X n = total M Y n) (i : M.Num) (hi : M.lt i n) :
    M.bit X i ↔ M.bit Y i := by
  refine ⟨h i hi,fun hy => ?_⟩
  by_contra hx
  exact (strict M h hi hx hy).2 he

def empty := (Partial.ones (Γ := []) .zero).eval M.toLFPInterp ScopedEnv.empty

theorem empty_bits (i : M.Num) : ¬ M.bit (empty M) i := by
  intro h
  have he : M.len (empty M) = M.zero := Partial.length_ones M .zero ScopedEnv.empty
  have hl := M.l1 _ _ h
  rw [he] at hl
  exact ltZero _ _ hl

theorem singleton (X : M.Str) (n : M.Num)
    (h : ∀ i, M.lt i n → M.bit X i → ∀ j, M.lt j n → M.bit X j → i = j) :
    M.le (total M X n) M.one := by
  by_cases hz : total M X n = M.zero
  · rw [hz]; exact M.b9 _
  obtain ⟨hi,hh,_⟩ := witness M hz
  have he : total M (Petal.extend M (empty M) n (first M X n)) n = M.one := by
    rw [extend M hi (empty_bits M _),no_hits M (fun i _ => empty_bits M i),zeroAdd]
  rw [← he]
  exact mono M fun j hj hg => (Petal.extend_iff _ _ _ _ _).mpr
    ⟨hj,Or.inr (h j hj hg _ hi hh)⟩

end Count

namespace Link

variable (T : M.Str) (N n t : M.Num) (K : M.Str)

def uniqueRows :=
  ∀ i, M.lt i N → ∀ j, M.lt j N →
    (∀ v, M.lt v n → (M.bit T (coord M n i v) ↔ M.bit T (coord M n j v))) → i = j

theorem fits_sub {i : M.Num} (h : fits M T n i t K) :
    ∀ v, M.lt v n → M.bit K v → M.bit (row M T n i) v :=
  fun v hv hk => (entry _ _ _ _ _).mpr ⟨hv,h.2 v hv hk⟩

theorem fits_equal {i : M.Num} (h : fits M T n i t K) (he : Count.total M K n = t)
    (v : M.Num) (hv : M.lt v n) : M.bit K v ↔ M.bit T (coord M n i v) := by
  have hm := Count.same M (fits_sub M T n t K h) (he.trans h.1.symm) v hv
  rwa [entry,and_iff_right hv] at hm

theorem terminal (hu : uniqueRows M T N n) (he : Count.total M K n = t) :
    M.le (count M T N n t K) M.one := by
  apply Count.singleton
  intro i hi hf j hj hg
  apply hu i hi j hj
  have h₁ := ((matches_iff M T N n t K i).mp hf).2
  have h₂ := ((matches_iff M T N n t K j).mp hg).2
  exact fun v hv => (fits_equal M T n t K h₁ he v hv).symm.trans
    (fits_equal M T n t K h₂ he v hv)

theorem gap (hu : uniqueRows M T N n) (h : M.lt M.one (count M T N n t K)) :
    M.lt (Count.total M K n) t := by
  obtain ⟨_,hf⟩ := violation M T N n t K _ h
  have hl := Count.mono M (fits_sub M T n t K hf)
  change M.le (Count.total M K n) (width M T n (first M T N n t K)) at hl
  rw [hf.1] at hl
  exact ⟨hl,
    fun he => h.2 (M.b7 _ _ h.1 (terminal M T N n t K hu he))⟩

end Link

end Internal
end FeasibleLowerBounds
