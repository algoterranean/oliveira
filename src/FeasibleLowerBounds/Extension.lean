module
public import FeasibleLowerBounds.Proper

/-! A bounded-minimization term for a violating one-vertex extension of a supplied link key. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Descent
open Link Petal

variable (M : VPVModel.{u})

def extendTerm (K : LFPStrTerm Γ) (n v : LFPNumTerm Γ) :=
  LFPStrTerm.compStr (.var .here) insertTest (.consNum n (.consNum v (.consStr K .nil)))

def countTerm (X U : LFPStrTerm Γ) (w h k : LFPNumTerm Γ) :=
  Count.term (flagTerm X h w k U) h

abbrev Args := [Sort2.num,.num,.num,.num,.str,.str]

def exceeds : OpenFormula (.num :: Args) :=
  let v := LFPNumTerm.var (Γ := .num :: Args) .here
  let n := LFPNumTerm.var (Γ := .num :: Args) (.there .here)
  let N := LFPNumTerm.var (Γ := .num :: Args) (.there (.there .here))
  let t := LFPNumTerm.var (Γ := .num :: Args) (.there (.there (.there .here)))
  let B := LFPNumTerm.var (Γ := .num :: Args) (.there (.there (.there (.there .here))))
  let T := LFPStrTerm.svar (Γ := .num :: Args)
    (.there (.there (.there (.there (.there .here)))))
  let K := LFPStrTerm.svar (Γ := .num :: Args)
    (.there (.there (.there (.there (.there (.there .here))))))
  .and (.not (.bit K v)) (.not (.leNum (countTerm T (extendTerm K n v) n N t) B))

def findTerm (T K : LFPStrTerm Γ) (n N t B : LFPNumTerm Γ) :=
  LFPNumTerm.minNum (.var .here) exceeds
    (.consNum n (.consNum N (.consNum t (.consNum B (.consStr T (.consStr K .nil))))))

variable (T K : M.Str) (n N t B : M.Num)

def data : Context M Args := ScopedEnv.cons n (ScopedEnv.cons N
  (ScopedEnv.cons t (ScopedEnv.cons B (ScopedEnv.cons T (Count.on M K)))))

def find := M.minNumVal (.var .here) exceeds (data M T K n N t B)

theorem find_spec (X U : LFPStrTerm Γ) (w h k b : LFPNumTerm Γ) (ρ : Context M Γ) :
    (findTerm X U w h k b).eval M.toLFPInterp ρ =
      find M (X.eval M.toLFPInterp ρ) (U.eval M.toLFPInterp ρ) (w.eval M.toLFPInterp ρ)
        (h.eval M.toLFPInterp ρ) (k.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ) := rfl

theorem notLe {a b : M.Num} (h : ¬M.le a b) : M.lt b a := by
  have he := (M.b10 _ _).resolve_left h
  exact ⟨he,fun e => h (by rw [e]; exact reflN _ _)⟩

theorem hit (h : M.lt (find M T K n N t B) n) :
    let v := find M T K n N t B
    ¬ M.bit K v ∧ M.lt B (count M T N n t (extend M K n v)) := by
  have he := M.minNum_sat (.var .here) exceeds (data M T K n N t B) h
  exact ⟨he.1,notLe M he.2⟩

theorem stop (h : ¬M.lt (find M T K n N t B) n) :
    maximal M T K n N t B := by
  have he : find M T K n N t B = n := by
    by_contra hn
    exact h ⟨M.minNum_le (.var .here) exceeds (data M T K n N t B),hn⟩
  intro v hv hk
  by_contra hh
  have hlt : M.lt v (find M T K n N t B) := by rw [he]; exact hv
  exact M.minNum_minimal (.var .here) exceeds (data M T K n N t B) v hlt ⟨hk,hh⟩

end Descent


namespace Branch

variable (M : VPVModel.{u})
abbrev Args := [Sort2.num,.num,.str,.str]

def cap : L2NumTerm Args :=
  .add (.len (.there (.there .here))) (.len (.there (.there (.there .here))))

def test : OpenFormula (.num :: Args) :=
  let i := LFPNumTerm.var (Γ := .num :: Args) .here
  let x := LFPNumTerm.var (Γ := .num :: Args) (.there .here)
  let y := LFPNumTerm.var (Γ := .num :: Args) (.there (.there .here))
  let yes := LFPStrTerm.svar (Γ := .num :: Args) (.there (.there (.there .here)))
  let no := LFPStrTerm.svar (Γ := .num :: Args) (.there (.there (.there (.there .here))))
  let b := OpenFormula.and (.leNum x y) (.not (.eqNum x y))
  .or (.and b (.bit yes i)) (.and (.not b) (.bit no i))

def select (a b : M.Num) (X Y : M.Str) := M.compStrVal cap test
  (ScopedEnv.cons a (ScopedEnv.cons b (ScopedEnv.cons X (Count.on M Y))))

def term (a b : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) :=
  LFPStrTerm.compStr cap test (.consNum a (.consNum b (.consStr X (.consStr Y .nil))))

theorem term_spec (a b : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term a b X Y).eval M.toLFPInterp ρ =
      select M (a.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ)
        (X.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ) := rfl

theorem bit (a b : M.Num) (X Y : M.Str) (i : M.Num) :
    M.bit (select M a b X Y) i ↔
      M.lt i (M.add (M.len X) (M.len Y)) ∧
        (M.lt a b ∧ M.bit X i ∨ ¬M.lt a b ∧ M.bit Y i) :=
  M.compStr_bit _ _ _ _

theorem yes {a b : M.Num} (X Y : M.Str) (h : M.lt a b) : select M a b X Y = X := by
  apply M.str_ext
  intro i
  rw [bit]
  simp only [h,true_and,not_true_eq_false,false_and,or_false]
  exact and_iff_right_of_imp fun hx => ltLe M (M.l1 _ _ hx) (M.b8 _ _)

theorem no {a b : M.Num} (X Y : M.Str) (h : ¬ M.lt a b) : select M a b X Y = Y := by
  apply M.str_ext
  intro i
  rw [bit]
  simp only [h,false_and,not_false_eq_true,true_and,false_or]
  rw [addComm]
  exact and_iff_right_of_imp fun hy => ltLe M (M.l1 _ _ hy) (M.b8 _ _)

end Branch

end Internal
end FeasibleLowerBounds
