module
public import FeasibleLowerBounds.Flat

/-! Exact discarded-pair flags and a sharpened bound inside every VPV model. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Pairs
open Small Descent Link Layers Family
abbrev Args := [Sort2.num,.num,.str,.str]
def check : Sigma0BFormula (Matrix.Cell Args) :=
  let j := LFPNumTerm.var (Γ := Matrix.Cell Args) .here
  let i := LFPNumTerm.var (Γ := Matrix.Cell Args) (.there .here)
  let w := LFPNumTerm.var (Γ := Matrix.Cell Args) (.there (.there .here))
  let k := LFPNumTerm.var (Γ := Matrix.Cell Args) (.there (.there (.there .here)))
  let S := LFPStrTerm.svar (Γ := Matrix.Cell Args) (.there (.there (.there (.there .here))))
  let T := LFPStrTerm.svar (Γ := Matrix.Cell Args) (.there (.there (.there (.there (.there .here)))))
  .eqNum (Count.term (Count.combine false w (rowTerm S w i) (rowTerm T w j)) w) k

variable (M : VPVModel.{u}) (S T : M.Str) (a b w r P : M.Num) (q : ℕ)

def params : Context M Args :=
  ScopedEnv.cons w (ScopedEnv.cons (num M (q+1)) (ScopedEnv.cons S (Count.on M T)))

def flags := Matrix.make M check (params M S T w q) b a

theorem flag {i j : M.Num} (hi : M.lt i a) (hj : M.lt j b) :
    M.bit (flags M S T a b w q) (coord M b i j) ↔ bad M w q (row M S w i) (row M T w j) :=
  Matrix.at_cell M check (params M S T w q) b a hi hj

def portion (d : ℕ) :=
  Mask.matrix M (flags M S T a b w q) (layerFlags M S w a d) (Count.allOnes M b) b a

def limit (A : M.Num) (q : ℕ) := M.mul (pow M A (q+1)) (num M (2^q))

theorem cancellation (A : M.Num) {d : ℕ} (hd : d ≤ q) :
    M.le (M.mul (M.mul (pow M A (q+1-d)) (num M (2^d))) (pow M A d)) (limit M A q) := by
  rw [mulAssoc,mulComm M (num M (2^d)),← mulAssoc,← Small.pow_add,
    show q+1-d+d = q+1 by omega]
  exact mulMonoL M _ ((Small.le_iff _).mpr (Nat.pow_le_pow_right (by decide) hd))

variable (hr : r = num M q) (hs : regular M S w a r) (ht : regular M T w b r)
    (hl : links M S w a r P q) (hk : links M T w b r P q)

include hr ht hl hk in
theorem portion_bound {d : ℕ} (hd : d ≤ q) :
    M.le (Count.total M (portion M S T a b w q d) (M.mul a b)) (limit M (M.mul r P) q) := by
  let E := flags M S T a b w q
  let X := layerFlags M S w a d
  let F := Count.allOnes M b
  let B := M.mul (pow M (M.mul r P) (q+1-d)) (num M (2^d))
  let Z := portion M S T a b w q d
  rw [Rectangle.flat]
  apply M.le_trans _ (cancellation M q (M.mul r P) hd)
  apply M.le_trans _ (mulMonoL M B (layer_bound M S w a r P q hl hd))
  apply Partial.selectedUpper M _ _ _ X a B (Rectangle.bound M false Z b b b)
  · intro i hi hx
    have hw := ((membership _ _ _ _ _ _).mp hx).2
    apply partners M w q d (row M S w i) T b r P hr ht hk hd hw (Mask.row M E X F b a i)
    intro j hj he
    exact (flag M S T a b w q hi hj).mp ((Mask.row_iff M E X F b a hi hj).mp he).2.2
  · intro i hi hx
    apply Count.no_hits M (X := Mask.row M E X F b a i)
    intro j hj he
    exact hx ((Mask.row_iff M E X F b a hi hj).mp he).1


/- These are occurrence counts. Distinct pairs with the same union have distinct addresses. -/
include hr hs ht hl hk in
theorem sharp :
    M.le (Count.total M (flags M S T a b w q) (M.mul a b))
      (M.mul (num M ((q+1)*2^q)) (pow M (M.mul r P) (q+1))) := by
  let R := flags M S T a b w q
  have h := Count.cover M (M.mul a b) R (List.range (q+1))
    (fun d j => M.bit (portion M S T a b w q d) j) (limit M (M.mul r P) q)
    (by
      intro d hd
      exact ⟨_,portion_bound M S T a b w r P q hr ht hl hk
        (Nat.le_of_lt_succ (List.mem_range.mp hd)),fun _ _ hx => hx⟩)
    (by
      intro v hv he
      obtain ⟨i,hi,j,hj,rfl⟩ := Rectangle.unpair M b hv
      obtain ⟨d,hd,hx⟩ := below M (hr ▸ (hs.2 i hi).1 : M.le (width M S w i) (num M q))
      refine ⟨d,List.mem_range.mpr (by omega),?_⟩
      exact (Mask.at_cell M R (layerFlags M S w a d) (Count.allOnes M b) b a hi hj).mpr
        ⟨(membership _ _ _ _ _ _).mpr ⟨hi,hx⟩,Count.all_bits M b j hj,he⟩)
  rw [List.length_range,limit,mulAssoc,mulComm M (num M (2^q)),← Small.mul,
    mulComm M (pow M (M.mul r P) (q+1))] at h
  exact h

include hr hs ht hl hk in
theorem bound :
    M.le (Count.total M (flags M S T a b w q) (M.mul a b))
      (M.mul (num M ((q+1)^2*2^q)) (pow M (M.mul r P) (q+1))) := by
  apply M.le_trans (sharp M S T a b w r P q hr hs ht hl hk)
  apply mulMonoR M
  apply (Small.le_iff M).mpr
  exact Nat.mul_le_mul_right _ (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))

end Pairs

end Internal
end FeasibleLowerBounds
