module
public import FeasibleLowerBounds.WordInterp

/-! Derive all the VPV axioms under the specified one-sorted word laws. In particular, both scan schemas are consequences of notation induction. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Erase
noncomputable section
variable {A : Ops.{0}} (L : Laws A)
local notation "I" => interp L

theorem tag_of (x : (interp L).Num) : A.tag (carrier L x) := (show A.Index from x).property

theorem test_at (p : OpenFormula (.num :: Γ)) (ρ : Context A Γ) (x : (interp L).Num) :
    (prop p).holds A (push (carrier L x) (pack A ρ)) ↔
      p.Realize I (ScopedEnv.cons x ρ) :=
  prop_spec L (Γ := .num :: Γ) (ScopedEnv.cons x ρ) p

theorem fill_iff (t : L2NumTerm Γ) (p : OpenFormula (.num :: Γ))
    (ρ : Context A Γ) (i : (interp L).Num) :
    (I).bit ((I).compStrVal t p ρ) i ↔
      (I).lt i (t.eval I ρ) ∧ p.Realize I (ScopedEnv.cons i ρ) := by
  have h := Probe.comprehension (prop p) (pack A ρ) L (bound_tag L ρ t) (tag_of L i)
  rw [test_at L p ρ i] at h
  apply h.trans
  rw [lt_iff,← bound_spec]

theorem min_facts (t : L2NumTerm Γ) (p : OpenFormula (.num :: Γ))
    (ρ : Context A Γ) (i : (interp L).Num) :
    let j := (I).minNumVal t p ρ
    let b := t.eval I ρ
    (I).le j b ∧ ((I).lt j b → p.Realize I (ScopedEnv.cons j ρ)) ∧
      ((I).lt i j → ¬p.Realize I (ScopedEnv.cons i ρ)) := by
  let j := (I).minNumVal t p ρ
  have h := Probe.minimum (prop p) (pack A ρ) L (bound_tag L ρ t) (tag_of L i)
  refine ⟨?_,fun hl => (test_at L p ρ j).mp (h.2.2.1 ?_),
    fun hl hm => h.2.2.2 ((lt_iff L _ _).mp hl) ((test_at L p ρ i).mpr hm)⟩
  · change A.le (carrier L j) (carrier L (t.eval I ρ))
    rw [← bound_spec L]
    exact h.2.1
  change A.lt (carrier L j) ((bound t).eval A (pack A ρ))
  rw [bound_spec L]
  exact (lt_iff L _ _).mp hl

theorem rec_base (G : LFPStrTerm Γ) (H : LFPStrTerm (.num :: .str :: Γ))
    (t : L2NumTerm (.num :: Γ)) (ρ : Context A Γ) :
    (I).limRecVal G H t (I).zero ρ = G.eval I ρ :=
  (L.base (str G) (str H) (bound t) (pack A ρ)).trans (str_spec L ρ G)

theorem rec_step (G : LFPStrTerm Γ) (H : LFPStrTerm (.num :: .str :: Γ))
    (t : L2NumTerm (.num :: Γ)) (k : (interp L).Num) (ρ : Context A Γ) (z : (interp L).Num) :
    (I).bit ((I).limRecVal G H t ((I).add k (I).one) ρ) z ↔
      (I).lt z (t.eval I (ScopedEnv.cons k ρ)) ∧
      (I).bit (H.eval I (ScopedEnv.cons k (ScopedEnv.cons ((I).limRecVal G H t k ρ) ρ))) z := by
  let X := (I).limRecVal G H t k ρ
  let σ : Context A (.num :: Γ) := ScopedEnv.cons k ρ
  let η : Context A (.num :: .str :: Γ) := ScopedEnv.cons k (ScopedEnv.cons X ρ)
  change A.bit (A.loop (str G) (str H) (bound t) (A.next (carrier L k)) (pack A ρ))
    (carrier L z) ↔ _
  rw [L.iteration _ _ _ (tag_of L k)]
  change A.bit (A.clip ((bound t).eval A (pack A σ)) ((str H).eval A (pack A η))) (carrier L z) ↔ _
  rw [L.clip_bit (bound_tag L σ t) (tag_of L z),bound_spec L,str_spec L,lt_iff]
  rfl


theorem diff_facts (X Y : A.W) (i : (interp L).Num) :
    let j := (I).fSE X Y
    (I).le j ((I).len X) ∧
    ((I).lt j ((I).len X) → ¬ ((I).bit X j ↔ (I).bit Y j)) ∧
    ((I).lt i j → ((I).bit X i ↔ (I).bit Y i)) := by
  have h := Probe.minimum different (pair X Y) L (L.marked X) (tag_of L i)
  refine ⟨h.2.1,fun hl => (different_spec _ _ _ _).mp (h.2.2.1 ((lt_iff L _ _).mp hl)),?_⟩
  intro hl
  exact Classical.byContradiction fun he => h.2.2.2 ((lt_iff L _ _).mp hl)
    ((different_spec A X Y _).mpr he)

def model : VPVModel where
  toLFPInterp := interp L
  b1 x := fun h => L.grow (tag_of L x) (congrArg (carrier L) h)
  b2 x y h := by
    have he : A.drop (A.next (carrier L x)) = A.drop (A.next (carrier L y)) :=
      congrArg A.drop (congrArg (carrier L) h)
    rw [L.undo (tag_of L x),L.undo (tag_of L y)] at he
    exact Subtype.ext he
  b3 x := Subtype.ext (L.add_zero (tag_of L x))
  b4 x y := Subtype.ext (L.add_next (tag_of L x) (tag_of L y))
  b5 x := Subtype.ext (L.mul_zero (tag_of L x))
  b6 x y := Subtype.ext (L.mul_next (tag_of L x) (tag_of L y))
  b7 x y h g := Subtype.ext (L.antisymm (tag_of L x) (tag_of L y) h g)
  b8 x y := L.inflation (tag_of L x) (tag_of L y)
  b9 x := L.bottom (tag_of L x)
  b10 x y := L.total (tag_of L x) (tag_of L y)
  b11 x y := (L.before (tag_of L x) (tag_of L y)).trans (lt_iff L x ((I).add y (I).one)).symm
  b12' := Subtype.ext L.drop_zero
  b12'' x h := Subtype.ext (L.restore (tag_of L x) (fun he => h (Subtype.ext he)))
  l1 X i h := (lt_iff L _ _).mpr (L.below X (tag_of L i) h)
  l2 X i h := L.top X (tag_of L i) (congrArg (carrier L) h)
  fSE_le X Y := (diff_facts L X Y (I).zero).1
  fSE_diff X Y := (diff_facts L X Y (I).zero).2.1
  fSE_minimal X Y i := (diff_facts L X Y i).2.2
  se' X Y h e := by
    apply L.ext X Y (congrArg (carrier L) h)
    intro i hi hl
    have he : (I).lt ⟨i,hi⟩ ((I).len X) := (lt_iff L _ _).mpr hl
    rw [← e] at he
    exact (diff_facts L X Y ⟨i,hi⟩).2.2 he
  compStr_bit := fill_iff L
  minNum_le t p ρ := (min_facts L t p ρ (I).zero).1
  minNum_sat t p ρ := (min_facts L t p ρ (I).zero).2.1
  minNum_minimal t p ρ i := (min_facts L t p ρ i).2.2
  limRec_zero := rec_base L
  limRec_succ := rec_step L

end
end Erase

end Word

end Internal
end FeasibleLowerBounds
