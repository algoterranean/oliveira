module
public import FeasibleLowerBounds.Reserve

/-! Exact subtraction of internal cardinalities and cancellation of additive budgets. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

theorem cancelLeL {a b c : M.Num} (h : M.le (M.add a b) (M.add a c)) : M.le b c := by
  by_contra hn
  have ht := addStrictL M a (Descent.notLe M hn)
  exact ht.2 (M.b7 _ _ ht.1 h)

theorem cancelLeR {a b c : M.Num} (h : M.le (M.add b a) (M.add c a)) : M.le b c := by
  rw [addComm M b,addComm M c] at h
  exact cancelLeL M h

namespace Count
def minusTest : OpenFormula [.num,.num,.str,.str] :=
  .and (.bit (.svar (.there (.there .here))) (.var .here))
    (.not (.bit (.svar (.there (.there (.there .here)))) (.var .here)))

def diffTerm (n : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) :=
  LFPStrTerm.compStr (.var .here) minusTest (.consNum n (.consStr X (.consStr Y .nil)))

variable (n : M.Num) (X Y : M.Str)

def diff := M.compStrVal (.var .here) minusTest (ScopedEnv.cons n (ScopedEnv.cons X (on M Y)))

theorem diff_spec (w : LFPNumTerm Γ) (A B : LFPStrTerm Γ) (ρ : Context M Γ) :
    (diffTerm w A B).eval M.toLFPInterp ρ =
      diff M (w.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ) := rfl

theorem diff_iff (i : M.Num) :
    M.bit (diff M n X Y) i ↔ M.lt i n ∧ M.bit X i ∧ ¬ M.bit Y i := M.compStr_bit _ _ _ _

theorem diff_le : M.le (total M (diff M n X Y) n) (total M X n) :=
  mono M fun i _ hi => ((diff_iff M n X Y i).mp hi).2.1

theorem split :
    M.add (total M (inter M n X Y) n) (total M (diff M n X Y) n) = total M X n := by
  let U := inter M n X Y
  let V := diff M n X Y
  have he : total M (union M n U V) n = total M X n := by
    apply congr M
    intro i hi
    rw [or_iff,show U = inter M n X Y from rfl,show V = diff M n X Y from rfl,and_iff,diff_iff]
    simp only [hi,true_and]
    exact ⟨fun h => h.elim And.left And.left,fun h => (Classical.em _).imp (And.intro h) (And.intro h)⟩
  have hz : total M (inter M n U V) n = M.zero := by
    apply no_hits M
    intro i _ hi
    obtain ⟨_,ha,hb⟩ := (and_iff _ _ _ _ _).mp hi
    exact ((diff_iff _ _ _ _ _).mp hb).2.2 ((and_iff _ _ _ _ _).mp ha).2.2
  have h := incl_excl M n U V
  rw [he,hz,M.b3] at h
  exact h.symm

theorem remainder (h : ∀ i, M.lt i n → M.bit Y i → M.bit X i) :
    M.add (total M Y n) (total M (diff M n X Y) n) = total M X n := by
  have hh : total M (inter M n X Y) n = total M Y n := by
    apply congr M
    intro i hi
    exact (and_iff _ _ _ _ _).trans ⟨fun h => h.2.2,fun hy => ⟨hi,h i hi hy,hy⟩⟩
  rw [← hh]
  exact split _ _ _ _

def remaining := diff M n (allOnes M n) X

theorem remaining_iff (i : M.Num) :
    M.bit (remaining M n X) i ↔ M.lt i n ∧ ¬ M.bit X i :=
  (diff_iff _ _ _ _ _).trans ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,all_bits _ _ _ h.1,h.2⟩⟩

theorem complement : M.add (total M X n) (total M (remaining M n X) n) = n :=
  (remainder M n _ X fun i hi _ => all_bits _ _ i hi).trans (full M _ _ (all_bits _ _))

end Count

end Internal
end FeasibleLowerBounds
