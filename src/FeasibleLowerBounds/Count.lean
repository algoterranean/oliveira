module
public import FeasibleLowerBounds.Loop

/-! A concrete VPV counter for the row flags of Section 6. The index is a model number, not a Lean natural. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

theorem leFromBits {X : M.Str} {n : M.Num}
    (h : ∀ i, M.bit X i → M.lt i n) : M.le (M.len X) n := by
  by_cases hz : M.len X = M.zero
  · rw [hz]; exact M.b9 _
  have he := M.b12'' _ hz
  exact he ▸ (succ_le M).mpr (h _ (M.l2 _ _ he))

theorem bitsToLen {X : M.Str} {n : M.Num}
    (h : ∀ i, M.lt i n → M.bit X i) : M.le n (M.len X) := by
  rcases M.b10 n (M.len X) with hn|hn
  · exact hn
  by_cases he : M.len X = n
  · rw [he]; exact reflN _ _
  exact ((M.l1 _ _ (h _ ⟨hn,he⟩)).2 rfl).elim

theorem lenOnes {X : M.Str} {n : M.Num}
    (h : ∀ i, M.bit X i ↔ M.lt i n) : M.len X = n :=
  M.b7 _ _ (leFromBits _ fun i => (h i).mp) (bitsToLen _ fun i => (h i).mpr)

theorem ltZero (x : M.Num) : ¬ M.lt x M.zero :=
  fun h => h.2 (M.b7 _ _ h.1 (M.b9 _))

theorem addOneMono {x y : M.Num} (h : M.le x y) :
    M.le (M.add x M.one) (M.add y M.one) :=
  (succ_le M).mpr ((M.b11 x y).mp h)

namespace Count

def on (X : M.Str) : Context M [.str] := ScopedEnv.cons X ScopedEnv.empty

def init : LFPStrTerm [.str] :=
  .compStr (Δ := []) .zero (.eqNum .zero .zero) .nil

/-- At the next stage make a unary string of the old length. Add one bit
at that length exactly when the current input flag is set. -/
def body : OpenFormula [.num,.num,.str,.str] :=
  let z := LFPNumTerm.var (Γ := [.num,.num,.str,.str]) .here
  let i := LFPNumTerm.var (Γ := [.num,.num,.str,.str]) (.there .here)
  let y := LFPStrTerm.svar (Γ := [.num,.num,.str,.str]) (.there (.there .here))
  let x := LFPStrTerm.svar (Γ := [.num,.num,.str,.str]) (.there (.there (.there .here)))
  .or (.and (.leNum z (.len y)) (.not (.eqNum z (.len y)))) (.bit x i)

def step : LFPStrTerm [.num,.str,.str] :=
  .compStr (.add (.len (.there .here)) .one) body
    (.consNum (.var .here) (.consStr (.svar (.there .here))
      (.consStr (.svar (.there (.there .here))) .nil)))

def counter : Loop [.str] := ⟨init,step,.add (.var .here) .one⟩

def total (X : M.Str) (n : M.Num) := M.len (counter.value M (on M X) n)

def term (X : LFPStrTerm Γ) (n : LFPNumTerm Γ) : LFPNumTerm Γ :=
  .len (.limRec init step counter.cap n (.consStr X .nil))

theorem term_spec (X : LFPStrTerm Γ) (i : LFPNumTerm Γ) (ρ : Context M Γ) :
    (term X i).eval M.toLFPInterp ρ =
      total M (X.eval M.toLFPInterp ρ) (i.eval M.toLFPInterp ρ) := rfl

theorem initial (X : M.Str) : M.len (init.eval M.toLFPInterp (on M X)) = M.zero := by
  apply lenOnes
  intro i
  simp only [init,LFPStrTerm.eval,M.compStr_bit,L2NumTerm.eval,OpenFormula.Realize,
    LFPNumTerm.eval,and_true]

theorem update_bit (X : M.Str) (i : M.Num) (Y : M.Str) (j : M.Num) :
    M.bit (counter.update M (on M X) i Y) j ↔
      M.lt j (M.add (M.len Y) M.one) ∧ (M.lt j (M.len Y) ∨ M.bit X i) := by
  simp only [counter,Loop.update,step,LFPStrTerm.eval,M.compStr_bit]
  rfl

theorem increment (X : M.Str) (i : M.Num) (Y : M.Str) (h : M.bit X i) :
    M.len (counter.update M (on M X) i Y) = M.add (M.len Y) M.one := by
  apply lenOnes
  intro j
  rw [update_bit]
  exact ⟨And.left,fun hj => ⟨hj,Or.inr h⟩⟩

theorem unchanged (X : M.Str) (i : M.Num) (Y : M.Str) (h : ¬M.bit X i) :
    M.len (counter.update M (on M X) i Y) = M.len Y := by
  apply lenOnes
  intro j
  rw [update_bit]
  exact ⟨fun H => H.2.resolve_right h,fun hj => ⟨(M.b11 _ _).mp hj.1,Or.inl hj⟩⟩


theorem fits (X : M.Str) (i : M.Num) (Y : M.Str) (h : M.le (M.len Y) i) :
    M.le (M.len (counter.update M (on M X) i Y)) (M.add i M.one) := by
  by_cases he : M.bit X i
  · rw [increment M _ _ _ he]
    exact addOneMono _ h
  · rw [unchanged M _ _ _ he]
    exact (M.b11 _ _ |>.mp h).1

theorem bounded (X : M.Str) (n : M.Num) : M.le (total M X n) n := by
  let φ : Sigma0BFormula [.num,.str,.str] :=
    .leNum (.len (.svar (.there .here))) (.var .here)
  apply counter.verify M φ (on M X) n
  · change M.le (M.len (init.eval M.toLFPInterp _)) M.zero
    rw [initial]; exact reflN _ _
  · intro i _ Y h
    have hf := fits M X i Y h
    exact ⟨hf,hf⟩

theorem zero (X : M.Str) : total M X M.zero = M.zero := by
  rw [total,counter.base]
  exact initial M X

theorem hit {X : M.Str} {i : M.Num} (h : M.bit X i) :
    total M X (M.add i M.one) = M.add (total M X i) M.one := by
  rw [total,counter.transition M _ _ (fits M X i _ (bounded M X i))]
  exact increment M X i _ h

theorem miss {X : M.Str} {i : M.Num} (h : ¬ M.bit X i) :
    total M X (M.add i M.one) = total M X i := by
  rw [total,counter.transition M _ _ (fits M X i _ (bounded M X i))]
  exact unchanged M X i _ h


theorem positive_of_hit {X : M.Str} {i n : M.Num} (hi : M.lt i n) (h : M.bit X i) :
    total M X n ≠ M.zero := by
  let φ : OpenFormula [.num,.num,.str] :=
    .imp (.not (.leNum (.var .here) (.var (.there .here))))
      (.not (.eqNum (term (.svar (.there (.there .here))) (.var .here)) .zero))
  have hn : ¬ M.le n i := fun hh => hi.2 (M.b7 _ _ hi.1 hh)
  refine M.open_ind φ (ScopedEnv.cons i (on M X))
    (fun h0 => (h0 (M.b9 _)).elim) ?_ n hn
  intro j ih hj
  change total M X (M.add j M.one) ≠ M.zero
  by_cases hx : M.bit X j
  · rw [hit M hx]; exact M.b1 _
  · rw [miss M hx]
    apply ih
    intro hji
    have hne : j ≠ i := by rintro rfl; exact hx h
    exact hj ((succ_le _).mpr ⟨hji,hne⟩)


def matchFlag : OpenFormula [.num,.num,.str] :=
  .bit (.svar (.there (.there .here))) (.var .here)

def first (X : M.Str) (n : M.Num) :=
  M.minNumVal (.var .here) matchFlag (ScopedEnv.cons n (on M X))

def firstTerm (X : LFPStrTerm Γ) (n : LFPNumTerm Γ) : LFPNumTerm Γ :=
  .minNum (.var .here) matchFlag (.consNum n (.consStr X .nil))

theorem firstTerm_spec (X : LFPStrTerm Γ) (n : LFPNumTerm Γ) (ρ : Context M Γ) :
    (firstTerm X n).eval M.toLFPInterp ρ =
      first M (X.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ) := rfl

theorem first_le (X : M.Str) (n : M.Num) : M.le (first M X n) n :=
  M.minNum_le (.var .here) matchFlag (ScopedEnv.cons n (on M X))

theorem first_hit {X : M.Str} {n : M.Num} (h : M.lt (first M X n) n) :
    M.bit X (first M X n) :=
  M.minNum_sat (.var .here) matchFlag (ScopedEnv.cons n (on M X)) h

theorem before {X : M.Str} {n i : M.Num} (h : M.lt i (first M X n)) :
    ¬ M.bit X i :=
  M.minNum_minimal (.var .here) matchFlag (ScopedEnv.cons n (on M X)) i h

theorem no_hits {X : M.Str} {n : M.Num} (h : ∀ i, M.lt i n → ¬M.bit X i) :
    total M X n = M.zero := by
  let φ : OpenFormula [.num,.str] :=
    .eqNum (term (.svar (.there .here)) (.var .here)) .zero
  refine upto M φ (on M X) n (zero M X) ?_
  intro i hi ih
  exact (miss M (h i hi)).trans ih

theorem positive_iff (X : M.Str) (n : M.Num) :
    total M X n ≠ M.zero ↔ M.lt (first M X n) n := by
  refine ⟨fun h => ⟨first_le M X n,fun he => h (no_hits M ?_)⟩,
    fun h => positive_of_hit M h (first_hit M h)⟩
  intro i hi
  exact before M (n := n) (he.symm ▸ hi)

theorem witness {X : M.Str} {n : M.Num} (h : total M X n ≠ M.zero) :
    M.lt (first M X n) n ∧ M.bit X (first M X n) ∧
      ∀ i, M.lt i (first M X n) → ¬ M.bit X i := by
  have hl := (positive_iff M X n).mp h
  exact ⟨hl,first_hit M hl,fun _ hi => before M hi⟩

/-- Total count zero is equivalent to failure of every individual position. -/
theorem zero_iff (X : M.Str) (n : M.Num) :
    total M X n = M.zero ↔ ∀ i, M.lt i n → ¬M.bit X i :=
  ⟨fun h _ hi hh => positive_of_hit M hi hh h,fun h => no_hits M h⟩

end Count

end Internal
end FeasibleLowerBounds
