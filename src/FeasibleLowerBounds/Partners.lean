module
public import FeasibleLowerBounds.Storage

/-! A fixed left term of size i admits at most 2^i A^(k-i) right partners of union size k. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Pairs
open Count Small Link Layers Family Descent

variable (M : VPVModel.{u}) (w : M.Num) (q i : ℕ) (X Y : M.Str)

def bad := total M (union M w X Y) w = num M (q+1)

theorem determined (hi : i ≤ q) (hx : total M X w = num M i) (hb : bad M w q X Y) :
    total M Y w = M.add (total M (inter M w X Y) w) (num M (q+1-i)) := by
  have h := incl_excl M w X Y
  unfold bad at hb
  rw [hb,hx,show q+1 = i+(q+1-i) by omega,Small.add,addAssoc,addComm M (num M (q+1-i))] at h
  exact addCancelL M h.symm

variable (T : M.Str) (N r P : M.Num)

def withKey (K : M.Str) (j : M.Num) :=
  bad M w q X (row M T w j) ∧ inter M w X (row M T w j) = K

theorem key_bound (hr : r = num M q) (ht : regular M T w N r)
    (hl : links M T w N r P q) (hi : i ≤ q) (hx : total M X w = num M i) (K : M.Str) :
    ∃ F, M.le (total M F N) (pow M (M.mul r P) (q+1-i)) ∧
      ∀ j, M.lt j N → withKey M w q X T K j → M.bit F j := by
  by_cases he : ∃ j, M.lt j N ∧ withKey M w q X T K j
  case neg =>
    refine ⟨empty M,?_,fun j hj h => (he ⟨j,hj,h⟩).elim⟩
    rw [no_hits M (fun j _ => empty_bits M j)]
    exact M.b9 _
  obtain ⟨j,hj,hb,hk⟩ := he
  have hk' : M.le (M.len K) w := by
    subst K
    exact leFromBits M fun v h => ((Count.and_iff _ _ _ _ _).mp h).1
  have hy : M.le (total M (row M T w j) w) (num M q) := hr ▸ (ht.2 j hj).1
  rw [determined M w q i X _ hi hx hb,hk] at hy
  obtain ⟨a,_,ha⟩ := below M (M.le_trans (M.b8 _ _) hy)
  rw [ha,← Small.add] at hy
  have hlink := hl a (q+1-i) ((Small.le_iff M).mp hy) K hk' ha
  rw [size_eq,Small.add,← ha] at hlink
  refine ⟨_,hlink,?_⟩
  intro b hlt h
  obtain ⟨hb',hk''⟩ := h
  apply (matches_iff _ _ _ _ _ _ _).mpr
  refine ⟨hlt,?_,?_⟩
  · rw [width,determined M w q i X _ hi hx hb',hk'']
  · intro v _ hK
    rw [← hk''] at hK
    exact ((entry _ _ _ _ _).mp ((Count.and_iff _ _ _ _ _).mp hK).2.2).2

theorem partners (hr : r = num M q) (ht : regular M T w N r)
    (hl : links M T w N r P q) (hi : i ≤ q) (hx : total M X w = num M i)
    (E : M.Str) (hE : ∀ j, M.lt j N → M.bit E j → bad M w q X (row M T w j)) :
    M.le (total M E N) (M.mul (pow M (M.mul r P) (q+1-i)) (num M (2^i))) := by
  obtain ⟨l,he,h⟩ := intersections M X w hx
  rw [← he]
  apply cover M N E l (withKey M w q X T)
  · exact fun K _ => key_bound M w q i X T N r P hr ht hl hi hx K
  · exact fun j hj hb => ⟨_,h (row M T w j),hE j hj hb,rfl⟩

end Pairs

end Internal
end FeasibleLowerBounds
