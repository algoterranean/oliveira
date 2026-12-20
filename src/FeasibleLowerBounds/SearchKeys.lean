module
public import FeasibleLowerBounds.Descent

/-! Searching a fixed number of positions for a key satisfying any open predicate in VPV. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Search
open Descent Petal

abbrev Args (Γ : List Sort2) := Sort2.num :: .str :: Γ

def key : LFPStrTerm (Args Γ) := .svar (.there .here)
def limit : LFPNumTerm (Args Γ) := .var .here

def result (φ : OpenFormula (.str :: Γ)) (q : LFPStrTerm (Args Γ)) : OpenFormula (Args Γ) :=
  (Sub.pushS q (Sub.lift (fun v => .there (.there v)))).propT φ

def trial : Sub (Args Γ) (.num :: Args Γ) :=
  let n : LFPNumTerm (.num :: Args Γ) := .var (.there .here)
  let U : LFPStrTerm (.num :: Args Γ) := .svar (.there (.there .here))
  Sub.pushN n (Sub.pushS (extendTerm U n (.var .here))
    (Sub.lift (fun v => .there (.there (.there v)))))

def test (φ : OpenFormula (.str :: Γ)) (q : LFPStrTerm (Args Γ)) :=
  trial.propT (result φ q)

def index (φ : OpenFormula (.str :: Γ)) (q : LFPStrTerm (Args Γ)) :=
  LFPNumTerm.minNum (.var .here) (test φ q) (Sub.lift (fun v => v)).tuple

def extendBy (x : LFPNumTerm (Args Γ)) : Sub (Args Γ) (Args Γ) :=
  Sub.pushN limit (Sub.pushS (extendTerm key limit x)
    (Sub.lift (fun v => .there (.there v))))

def seek (φ : OpenFormula (.str :: Γ)) : ℕ → LFPStrTerm (Args Γ)
  | 0 => key
  | j+1 =>
    let prev := seek φ j
    (extendBy (index φ prev)).strT prev

def applyTerm (φ : OpenFormula (.str :: Γ)) (j : ℕ) (n : LFPNumTerm Γ)
    (U : LFPStrTerm Γ) :=
  (Sub.pushN n (Sub.pushS U (Sub.lift (fun v => v)))).strT (seek φ j)

variable (M : VPVModel.{u}) (ρ : Context M Γ) (n : M.Num) (U : M.Str)
  (φ : OpenFormula (.str :: Γ))

def arg : Context M (Args Γ) := ScopedEnv.cons n (ScopedEnv.cons U ρ)

def holds (K : M.Str) := φ.Realize M.toLFPInterp (ScopedEnv.cons K ρ)

def answer (j : ℕ) := (seek φ j).eval M.toLFPInterp (arg M ρ n U)

def choice (j : ℕ) :=
  M.minNumVal (.var .here) (test φ (seek φ j)) (arg M ρ n U)

theorem applyTerm_spec (j : ℕ) (b : LFPNumTerm Γ) (X : LFPStrTerm Γ) :
    (applyTerm φ j b X).eval M.toLFPInterp ρ =
      answer M ρ (b.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) φ j := by
  have h : (Sub.lift (fun v => v)).Matches M.toLFPInterp ρ ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  exact ((h.pushS X).pushN b).evalS _

theorem result_spec (j : ℕ) :
    (result φ (seek φ j)).Realize M.toLFPInterp (arg M ρ n U) ↔
      holds M ρ φ (answer M ρ n U φ j) := by
  have h : (Sub.lift (fun v => .there (.there v))).Matches M.toLFPInterp
      (arg M ρ n U) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  exact (h.pushS _).realize φ

theorem test_spec (j : ℕ) (v : M.Num) :
    (test φ (seek φ j)).Realize M.toLFPInterp (ScopedEnv.cons v (arg M ρ n U)) ↔
      holds M ρ φ (answer M ρ n (extend M U n v) φ j) := by
  have h : trial.Matches M.toLFPInterp
      (ScopedEnv.cons v (arg M ρ n U)) (arg M ρ n (extend M U n v)) := by
    have hh : (Sub.lift (fun v => .there (.there (.there v))) :
        Sub Γ (.num :: Args Γ)).Matches M.toLFPInterp
        (ScopedEnv.cons v (arg M ρ n U)) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
    exact (hh.pushS (extendTerm (.svar (.there (.there .here)))
      (.var (.there .here)) (.var .here))).pushN (.var (.there .here))
  exact (h.realize _).trans (result_spec M ρ n _ φ j)

theorem index_spec (j : ℕ) :
    (index φ (seek φ j)).eval M.toLFPInterp (arg M ρ n U) = choice M ρ n U φ j := by
  have h : (Sub.lift (fun v => v)).Matches M.toLFPInterp (arg M ρ n U) (arg M ρ n U) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [index,LFPNumTerm.eval,h.tuple,choice]

theorem answer_succ (j : ℕ) : answer M ρ n U φ (j+1) =
    answer M ρ n (extend M U n (choice M ρ n U φ j)) φ j := by
  let x := index φ (seek φ j)
  have h : (Sub.lift (fun v => .there (.there v))).Matches M.toLFPInterp
      (arg M ρ n U) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  have he := (((h.pushS (extendTerm key limit x)).pushN limit).evalS (seek φ j))
  simp only [extendTerm_spec,x,index_spec] at he
  exact he


theorem step (j : ℕ) (v : M.Num) (hv : M.lt v n)
    (good : holds M ρ φ (answer M ρ n (extend M U n v) φ j)) :
    holds M ρ φ (answer M ρ n U φ (j+1)) := by
  let ψ := test φ (seek φ j)
  let η := arg M ρ n U
  have hl : M.lt (choice M ρ n U φ j) n := by
    refine ⟨M.minNum_le (.var .here) ψ η,fun he => ?_⟩
    have hlt : M.lt v (choice M ρ n U φ j) := by rw [he]; exact hv
    exact M.minNum_minimal (.var .here) ψ η v hlt ((test_spec M ρ n U φ j v).mpr good)
  rw [answer_succ]
  exact (test_spec M ρ n U φ j _).mp (M.minNum_sat (.var .here) ψ η hl)


theorem short (j : ℕ) (hU : M.le (M.len U) n) :
    M.le (M.len (answer M ρ n U φ j)) n := by
  induction j generalizing U with
  | zero => exact hU
  | succ j ih =>
    rw [answer_succ]
    apply ih
    apply leFromBits M
    exact fun v hv => ((extend_iff _ _ _ _ _).mp hv).1

theorem complete (K : M.Str) (j : ℕ)
    (hK : M.le (M.len K) n) (hU : M.le (M.len U) n)
    (sub : ∀ i, M.lt i n → M.bit U i → M.bit K i)
    (size : shift M (Count.total M U n) j = Count.total M K n)
    (good : holds M ρ φ K) :
    holds M ρ φ (answer M ρ n U φ j) := by
  induction j generalizing U with
  | zero =>
    have he : U = K := by
      apply M.str_ext
      intro i
      by_cases hi : M.lt i n
      · exact Count.same M sub size i hi
      · exact iff_of_false (fun h => hi (ltLe M (M.l1 _ _ h) hU))
          (fun h => hi (ltLe M (M.l1 _ _ h) hK))
    rw [he]
    exact good
  | succ j ih =>
    have hlt := shift_lt M (Count.total M U n) j
    rw [size] at hlt
    have hex : ∃ v, M.lt v n ∧ M.bit K v ∧ ¬M.bit U v := by
      by_contra! h
      exact hlt.2 (M.b7 _ _ hlt.1 (Count.mono M h))
    obtain ⟨v,hv,hk,hu⟩ := hex
    apply step M ρ n U φ j v hv
    apply ih
    · exact leFromBits M fun i hi => ((extend_iff _ _ _ _ _).mp hi).1
    · intro i hi he
      rcases ((extend_iff _ _ _ _ _).mp he).2 with h|rfl
      · exact sub _ hi h
      · exact hk
    · rw [Count.extend M hv hu,shift_succ,size]

theorem from_empty (K : M.Str) (j : ℕ) (hK : M.le (M.len K) n)
    (size : shift M M.zero j = Count.total M K n) (good : holds M ρ φ K) :
    holds M ρ φ (answer M ρ n (Count.empty M) φ j) := by
  have hl : M.len (Count.empty M) = M.zero := Partial.length_ones M .zero ScopedEnv.empty
  apply complete M ρ n _ φ K j hK (by rw [hl]; exact M.b9 _)
    (fun _ _ h => (Count.empty_bits M _ h).elim) _ good
  rwa [Count.no_hits M (fun i _ => Count.empty_bits M i)]

end Search

end Internal
end FeasibleLowerBounds
