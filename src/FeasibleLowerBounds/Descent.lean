module
public import FeasibleLowerBounds.Extension

/-! Fixed-depth descent from an arbitrary violating key to a core with controlled extensions. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Descent
open Petal Link

variable (M : VPVModel.{u})

def shift (a : M.Num) : ℕ → M.Num
  | 0 => a
  | j+1 => M.add (shift a j) M.one

theorem shift_succ (a : M.Num) (j : ℕ) :
    shift M (M.add a M.one) j = shift M a (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun x => M.add x M.one) ih

theorem shift_lt (a : M.Num) (j : ℕ) : M.lt a (shift M a (j+1)) := by
  induction j with
  | zero => exact succN M a
  | succ j ih => exact ltLe M ih (succN M _).1

def pow (a : M.Num) : ℕ → M.Num
  | 0 => M.one
  | j+1 => M.mul (pow a j) a

def powTerm (a : LFPNumTerm Γ) : ℕ → LFPNumTerm Γ
  | 0 => .one
  | j+1 => .mul (powTerm a j) a

theorem powTerm_spec (a : LFPNumTerm Γ) (j : ℕ) (ρ : Context M Γ) :
    (powTerm a j).eval M.toLFPInterp ρ = pow M (a.eval M.toLFPInterp ρ) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun x => M.mul x (a.eval M.toLFPInterp ρ)) ih

def walk (T : M.Str) (n N t A : M.Num) : ℕ → M.Str → M.Str
  | 0, K => K
  | d+1, K =>
    let v := find M T K n N t (pow M A d)
    Branch.select M v n (walk T n N t A d (extend M K n v)) K

def walkTerm (T : LFPStrTerm Γ) (n N t A : LFPNumTerm Γ) : ℕ → LFPStrTerm Γ → LFPStrTerm Γ
  | 0, K => K
  | d+1, K =>
    let v := findTerm T K n N t (powTerm A d)
    Branch.term v n (walkTerm T n N t A d (extendTerm K n v)) K

theorem extendTerm_spec (K : LFPStrTerm Γ) (n v : LFPNumTerm Γ) (ρ : Context M Γ) :
    (extendTerm K n v).eval M.toLFPInterp ρ =
      extend M (K.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ) (v.eval M.toLFPInterp ρ) := rfl

theorem walkTerm_spec (T K : LFPStrTerm Γ) (n N t A : LFPNumTerm Γ) (d : ℕ) (ρ : Context M Γ) :
    (walkTerm T n N t A d K).eval M.toLFPInterp ρ =
      walk M (T.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ) (N.eval M.toLFPInterp ρ)
        (t.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ) d (K.eval M.toLFPInterp ρ) := by
  induction d generalizing K with
  | zero => rfl
  | succ d ih =>
    simp only [walkTerm,walk,Branch.term_spec,ih,extendTerm_spec,find_spec,powTerm_spec]

variable (T : M.Str) (n N t A : M.Num)

theorem walk_spec (unique : uniqueRows M T N n) (d : ℕ) (K : M.Str)
    (size : shift M (Count.total M K n) d = t)
    (bad : M.lt (pow M A d) (count M T N n t K)) :
    let U := walk M T n N t A d K
    ∃ j : ℕ, j < d ∧ shift M (Count.total M U n) (j+1) = t ∧
      maximal M T U n N t (pow M A j) ∧
      M.lt (M.mul (pow M A j) A) (count M T N n t U) := by
  induction d generalizing K with
  | zero =>
    exact (bad.2 (M.b7 _ _ bad.1 (terminal M T N n t K unique size))).elim
  | succ d ih =>
    let b := pow M A d
    let v := find M T K n N t b
    by_cases hv : M.lt v n
    · obtain ⟨hk,hb⟩ := hit M T K n N t b hv
      have hs : shift M (Count.total M (extend M K n v) n) d = t := by
        rw [Count.extend M hv hk,shift_succ,size]
      obtain ⟨j,hj,hh⟩ := ih (extend M K n v) hs hb
      simp only [walk]
      rw [Branch.yes M _ _ hv]
      exact ⟨j,by omega,hh⟩
    · simp only [walk]
      rw [Branch.no M _ _ hv]
      exact ⟨d,by omega,size,stop M T K n N t b hv,bad⟩

theorem from_violation (unique : uniqueRows M T N n) (r P : M.Num) (ht : M.le t r)
    (d : ℕ) (K : M.Str) (size : shift M (Count.total M K n) d = t)
    (bad : M.lt (pow M (M.mul r P) d) (count M T N n t K)) :
    let U := walk M T n N t (M.mul r P) d K
    let D := Selection.choose M T U n N t P
    M.lt (Count.total M U n) t ∧ Selection.good M T U n N t P D := by
  obtain ⟨j,_,hs,hm,hv⟩ := walk_spec M T n N t _ unique d K size bad
  have hgap := shift_lt M (Count.total M (walk M T n N t (M.mul r P) d K) n) j
  rw [hs] at hgap
  exact ⟨hgap,Selection.greedy M T _ n N t _ r P ht hgap hm hv⟩

end Descent

end Internal
end FeasibleLowerBounds
