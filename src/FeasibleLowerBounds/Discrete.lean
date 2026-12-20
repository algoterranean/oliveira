module
public import FeasibleLowerBounds.Semiring

/-! Order, cancellation and the existence of differences. The induction formula in the existence argument is x + v ≤ y, with x and y as parameters. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Bootstrap
set_option linter.unusedSectionVars false
variable {R : Type} [Zero R] [Add R] [Mul R] [LE R]
variable (D : Elementary R)
namespace Elementary
include D

theorem cancel (x y : R) : ∀ z, x+z = y+z → x=y := by
  refine D.ind (p := fun z => x+z = y+z → x=y) (by open_arith) ?_ ?_
  · rw [D.az,D.az]
    exact id
  · intro z ih he
    rw [D.asucc,D.asucc] at he
    exact ih (D.injective he)

theorem absorb (x : R) : ∀ z, x+z ≤ x → z=0 := by
  refine D.ind (p := fun z => x+z ≤ x → z=0) (by open_arith) (fun _ => rfl) ?_
  intro z ih hs
  rw [D.asucc,D.osucc] at hs
  exact (hs.2 (by rw [ih hs.1,D.az])).elim

theorem diff {x y : R} (h : x ≤ y) : ∃ z, y = x+z := by
  by_contra hn
  have hall : ∀ z, x+z ≤ y := by
    refine D.ind (p := fun z => x+z ≤ y) (by open_arith) ?_ ?_
    · rwa [D.az]
    · intro z ih
      rw [D.asucc,D.osucc]
      exact ⟨ih,fun e => hn ⟨z,e.symm⟩⟩
  have h' := hall (D.s y)
  rw [D.comm,D.sa,D.osucc] at h'
  exact h'.2 (by rw [D.absorb _ _ h'.1,D.az])

theorem extend (x z : R) : x ≤ x+z := by
  by_contra hn
  have hl := (D.total x (x+z)).resolve_left hn
  have he := D.absorb _ _ hl
  exact hn (by rw [he,D.az]; exact D.refl x)

theorem trans {x y z : R} (h : x ≤ y) (g : y ≤ z) : x ≤ z := by
  obtain ⟨u,rfl⟩ := D.diff h
  obtain ⟨v,rfl⟩ := D.diff g
  rw [D.assoc]
  exact D.extend _ _

theorem antisymm {x y : R} (h : x ≤ y) (g : y ≤ x) : x = y := by
  obtain ⟨u,rfl⟩ := D.diff h
  rw [D.absorb x u g,D.az]

theorem translate (x y z : R) : x+z ≤ y+z ↔ x ≤ y := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := D.diff h
    rw [D.assoc,D.comm z w,← D.assoc] at hw
    rw [D.cancel y (x+w) z hw]
    exact D.extend _ _
  · intro h
    obtain ⟨w,rfl⟩ := D.diff h
    rw [D.assoc x w z,D.comm w z,← D.assoc]
    exact D.extend _ _

theorem factor_ne {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  obtain ⟨z,rfl⟩ := D.diff ((D.osucc 0 y).mpr ⟨D.oz y,Ne.symm hy⟩)
  rw [D.dist,D.mul_one]
  intro he
  exact hx (D.antisymm (by rw [← he]; exact D.extend _ _) (D.oz _))

theorem mul_strict {x y z : R} (hx : x ≠ 0) (hy : y ≤ z) (hn : y ≠ z) :
    x*y ≤ x*z ∧ x*y ≠ x*z := by
  obtain ⟨w,rfl⟩ := D.diff hy
  have hw : w ≠ 0 := fun h => hn (by rw [h,D.az])
  rw [D.dist]
  exact ⟨D.extend _ _,fun h => D.factor_ne hx hw (D.absorb _ _ (by rw [← h]; exact D.refl _))⟩

@[instance_reducible] noncomputable def order : LinearOrder R where
  le := (· ≤ ·)
  le_refl := D.refl
  le_trans _ _ _ := D.trans
  le_antisymm _ _ := D.antisymm
  le_total := D.total
  toDecidableLE := fun _ _ => Classical.propDecidable _

end Elementary

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
