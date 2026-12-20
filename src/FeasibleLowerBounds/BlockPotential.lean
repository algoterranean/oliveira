module
public import FeasibleLowerBounds.SignedExact

/-! A power potential for the sparse restriction. Each hit contributes b, and each missing hit contributes the number of still available positions of that support. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Sparse
open scoped Classical

noncomputable def value (b h m : M.Num) : ℕ → M.Num
  | 0 => M.one
  | j+1 => M.mul (value b h m j) (if M.le (num M (j+1)) h then b else m)

def term (B H R : LFPNumTerm Γ) : ℕ → LFPNumTerm Γ
  | 0 => .one
  | j+1 => .mul (term B H R j)
      (.len (Branch.cond (.leNum (literal (j+1)) H) (Partial.ones B) (Partial.ones R)))

theorem term_spec (B H R : LFPNumTerm Γ) (t : ℕ) (ρ : Context M Γ) :
    (term B H R t).eval M.toLFPInterp ρ = value M (B.eval M.toLFPInterp ρ)
      (H.eval M.toLFPInterp ρ) (R.eval M.toLFPInterp ρ) t := by
  induction t with
  | zero => rfl
  | succ j ih =>
    simp only [value,term,LFPNumTerm.eval,ih]
    have e : (OpenFormula.leNum (literal (j+1)) H).Realize M.toLFPInterp ρ ↔
        M.le (num M (j+1)) (H.eval M.toLFPInterp ρ) := by
      simp only [OpenFormula.Realize,literal_spec]
    split
    · rename_i h
      rw [Branch.cond_yes _ _ _ _ _ (e.mpr h),Partial.length_ones]
    rename_i h
    rw [Branch.cond_no _ _ _ _ _ (mt e.mp h),Partial.length_ones]

variable (b h m : M.Num)

theorem cap {n : M.Num} (hb : M.le b n) (hm : M.le m n) (t : ℕ) :
    M.le (value M b h m t) (pow M n t) := by
  induction t with
  | zero => exact reflN _ _
  | succ t ih =>
    rw [value,pow]
    exact mulMonoBoth M ih (by split <;> assumption)

theorem full {t : ℕ} (he : M.le (num M t) h) :
    value M b h m t = pow M b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [value,ite_eq_left he,ih (M.le_trans ((Small.le_iff M).mpr (Nat.le_succ _)) he)]
    rfl

theorem factors (j d : ℕ) :
    value M b (num M j) m (j+d) = M.mul (pow M b j) (pow M m d) := by
  induction d with
  | zero => rw [Nat.add_zero,pow,mulOne,full M b _ _ (reflN _ _)]
  | succ d ih =>
    have hn : ¬M.le (num M (j+d+1)) (num M j) := by rw [Small.le_iff]; omega
    rw [Nat.add_succ,value,ite_eq_right hn,ih,mulAssoc]
    rfl

theorem initial (t : ℕ) : value M b M.zero m t = pow M m t := by
  have e := factors M b m 0 t
  rw [Nat.zero_add,pow,oneMul] at e
  exact e

theorem increase (a : M.Num) {t : ℕ} (ht : M.lt h (num M t)) :
    M.le (M.add (M.mul b (value M b h m t))
        (M.mul a (value M b (M.add h M.one) m t)))
      (M.mul b (value M b h (M.add m a) t)) := by
  obtain ⟨j,hj,rfl⟩ := Small.below M ht.1
  have hne : j ≠ t := fun e => ht.2 (congrArg (num M) e)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ t by omega)
  subst t
  rw [← Small.succ,factors,show j+1+d = j+(d+1) by omega,factors,factors,
    pow,pow,pow]
  have hm : M.le (pow M m d) (pow M (M.add m a) d) := by
    clear ht hj hne
    induction d with
    | zero => exact reflN _ _
    | succ d ih => exact mulMonoBoth M ih (M.b8 _ _)
  have e (u v : M.Num) : M.mul a (M.mul (M.mul u b) v) = M.mul b (M.mul u (M.mul v a)) := by
    rw [mulComm M a,mulComm M u b,mulAssoc,mulAssoc]
  rw [e,← mulAdd,← mulAdd,← mulAdd]
  exact mulMonoL M _ (mulMonoL M _ (mulMonoR M hm _))

end Sparse


end FeasibleLowerBounds.Internal.Restriction
