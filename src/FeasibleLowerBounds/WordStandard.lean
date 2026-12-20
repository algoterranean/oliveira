module
public import FeasibleLowerBounds.BinaryWord

/-! The word laws have a model using ordinary binary naturals, halving and low-bit truncation. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace BinaryWord

theorem unary_inj {a b : ℕ} (h : unary a = unary b) : a = b :=
  (usize a).symm.trans ((congrArg Nat.size h).trans (usize b))

theorem below (X i : ℕ) (hi : ops.tag i) (h : ops.bit X i) :
    ops.lt i (ops.mark X) := by
  apply (lt_eq hi (canonical X.size)).mpr
  rw [usize]
  obtain ⟨hl,hn⟩ := standardVPVModel.l1 X i.size h
  exact Nat.lt_of_le_of_ne hl hn

theorem ext (X Y : ℕ) (he : ops.mark X = ops.mark Y)
    (h : ∀ i, ops.tag i → ops.lt i (ops.mark X) → (ops.bit X i ↔ ops.bit Y i)) : X = Y := by
  apply standardVPVModel.se (X := X) (Y := Y) (unary_inj (a := X.size) (b := Y.size) he)
  intro i hi
  change ℕ at i
  have hl : i < X.size := Nat.lt_of_le_of_ne hi.1 hi.2
  have h₁ : ops.lt (unary i) (unary X.size) := by
    rw [lt_eq (canonical i) (canonical _),usize,usize]
    exact hl
  have hh : X.testBit (unary i).size = true ↔ Y.testBit (unary i).size = true := h _ (canonical i) h₁
  rwa [usize] at hh

theorem base (g : Expr n) (h : Expr (n+2)) (t : Expr (n+1)) (ρ : Vec ℕ n) :
    loop g h t 0 ρ = g.eval ops ρ := by
  rw [loop,fold,ite_eq_left rfl,run_spec]

theorem step (g : Expr n) (h : Expr (n+2)) (t : Expr (n+1)) (x : ℕ) (ρ : Vec ℕ n) (hx : x ≠ 0) :
    let i := marker (x/2)
    loop g h t x ρ = clip (t.eval ops (push i ρ))
      (h.eval ops (push i (push (loop g h t (x/2) ρ) ρ))) := by
  dsimp only
  rw [loop,fold,ite_eq_right hx,run_spec,run_spec]
  rfl

theorem laws : Laws ops where
  marked x := canonical _
  empty := canonical 0
  unit := canonical 1
  plus _ _ := canonical _
  times _ _ := canonical _
  prior {x} h := by
    by_cases hz : x = 0
    · subst x; exact canonical 0
    obtain ⟨d,rfl⟩ := decompose h hz
    change ops.tag (unary (d+1) / 2)
    rw [half]; exact canonical _
  drop_zero := rfl
  grow {x} _ := fun h => Nat.succ_ne_zero _ (unary_inj (b := 0) (a := x.size+1) h)
  undo {x} h := (half x.size).trans h
  restore {x} h hn := by
    obtain ⟨d,rfl⟩ := decompose h hn
    change unary ((unary (d+1) / 2).size + 1) = unary (d+1)
    rw [half,usize]
  add_zero {x} h := h
  add_next {x y} _ _ := by
    change unary (x.size + (unary (y.size+1)).size) = unary ((unary (x.size+y.size)).size+1)
    rw [usize,usize]; rfl
  mul_zero {x} _ := by
    change unary (x.size * 0) = 0
    rw [Nat.mul_zero]; rfl
  mul_next {x y} _ _ := by
    change unary (x.size * (unary (y.size+1)).size) = unary ((unary (x.size*y.size)).size+x.size)
    rw [usize,usize,Nat.mul_succ]
  antisymm hx hy h g := (tag_eq hx hy).mpr (Nat.le_antisymm h g)
  inflation {x y} _ _ := by
    change x.size ≤ (unary (x.size+y.size)).size
    rw [usize]; omega
  bottom _ := Nat.zero_le _
  total _ _ := Nat.le_total _ _
  before {x y} hx _ := by
    change x.size ≤ y.size ↔ ops.lt x (unary (y.size+1))
    rw [lt_eq hx (canonical _),usize]; omega
  below X {i} hi := below X i hi
  top X {i} _ h := standardVPVModel.l2 X i.size (unary_inj (a := i.size+1) (b := X.size) h)
  ext := ext
  clip_bit := clip_at
  clip_eq {b X} _ h := by
    change (unary X.size).size ≤ b.size at h
    rw [usize] at h
    exact Nat.mod_eq_of_lt (Nat.size_le.mp h)
  put_bit := put_at
  base := base
  step := step
  notation_ind p ρ hb hs x := by
    change ℕ at x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases h : x = 0
      · subst x; exact hb
      exact hs x h (ih (x/2) (by omega))


/-- The same compiled open claims hold for the ordinary binary interpreter. -/
theorem main_check {q : ℕ} (hq : 2 ≤ q) (v : Vec ℕ 9) : check (claim q) v :=
  (check_spec _ v).mp (Word.main hq ops laws v)

theorem powers_check (ℓ : ℕ) : ∃ N : ℕ, ∀ v : Vec ℕ 9, check (fixed ℓ N) v := by
  obtain ⟨N,h⟩ := Word.powers ℓ
  exact ⟨N,fun v => (check_spec _ v).mp (h ops laws v)⟩

end BinaryWord

end Word

end Internal
end FeasibleLowerBounds
