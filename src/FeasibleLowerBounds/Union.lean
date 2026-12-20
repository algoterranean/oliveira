module
public import FeasibleLowerBounds.Numerals

/-! Union, intersection and finite covers of internal indicator strings. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Count
open Small
variable (M : VPVModel.{u})

def bits (meet : Bool) : OpenFormula [.num,.num,.str,.str] :=
  let i := LFPNumTerm.var (Γ := [.num,.num,.str,.str]) .here
  let x := OpenFormula.bit (.svar (.there (.there .here))) i
  let y := OpenFormula.bit (.svar (.there (.there (.there .here)))) i
  if meet then .and x y else .or x y

def combine (meet : Bool) (n : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) :=
  LFPStrTerm.compStr (.var .here) (bits meet) (.consNum n (.consStr X (.consStr Y .nil)))

def both (meet : Bool) (n : M.Num) (X Y : M.Str) :=
  M.compStrVal (.var .here) (bits meet) (ScopedEnv.cons n (ScopedEnv.cons X (on M Y)))

theorem combine_spec (meet : Bool) (n : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) (ρ : Context M Γ) :
    (combine meet n X Y).eval M.toLFPInterp ρ = both M meet (n.eval M.toLFPInterp ρ)
      (X.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ) := rfl

abbrev union := both M false
abbrev inter := both M true

variable (n : M.Num) (X Y : M.Str)

theorem or_iff (i : M.Num) :
    M.bit (union M n X Y) i ↔ M.lt i n ∧ (M.bit X i ∨ M.bit Y i) := M.compStr_bit _ _ _ _

theorem and_iff (i : M.Num) :
    M.bit (inter M n X Y) i ↔ M.lt i n ∧ M.bit X i ∧ M.bit Y i := M.compStr_bit _ _ _ _

theorem incl_excl :
    M.add (total M (union M n X Y) n) (total M (inter M n X Y) n) =
    M.add (total M X n) (total M Y n) := by
  let Γ := [Sort2.num,.str,.str,.str,.str]
  let i := LFPNumTerm.var (Γ := Γ) .here
  let a := term (.svar (.there .here)) i
  let b := term (.svar (.there (.there .here))) i
  let c := term (.svar (.there (.there (.there .here)))) i
  let d := term (.svar (.there (.there (.there (.there .here))))) i
  let φ := OpenFormula.eqNum (.add a b) (.add c d)
  let U := union M n X Y
  let I := inter M n X Y
  let ρ : Context M [.str,.str,.str,.str] :=
    ScopedEnv.cons U (ScopedEnv.cons I (ScopedEnv.cons X (on M Y)))
  have he (j : M.Num) : φ.Realize M.toLFPInterp (ScopedEnv.cons j ρ) ↔
      M.add (total M U j) (total M I j) = M.add (total M X j) (total M Y j) := Iff.rfl
  apply (he n).mp
  refine upto M φ ρ n ?_ ?_
  · rw [he,zero,zero,zero,zero]
  intro j hj ih
  rw [he] at ih
  rw [he]
  have hu : M.bit U j ↔ M.bit X j ∨ M.bit Y j := (or_iff _ _ _ _ _).trans (and_iff_right hj)
  have hi : M.bit I j ↔ M.bit X j ∧ M.bit Y j := (and_iff _ _ _ _ _).trans (and_iff_right hj)
  by_cases hx : M.bit X j <;> by_cases hy : M.bit Y j
  · rw [hit M (hu.mpr (.inl hx)),hit M (hi.mpr ⟨hx,hy⟩),hit M hx,hit M hy,
      M.b4,M.b4,succAdd M (total M U j),succAdd M (total M X j),ih]
  · rw [hit M (hu.mpr (.inl hx)),miss M (hi.not.mpr (fun h => hy h.2)),
      hit M hx,miss M hy,succAdd,succAdd,ih]
  · rw [hit M (hu.mpr (.inr hy)),miss M (hi.not.mpr (fun h => hx h.1)),
      miss M hx,hit M hy,succAdd,M.b4,ih]
  · rw [miss M (hu.not.mpr (fun h => h.elim hx hy)),miss M (hi.not.mpr (fun h => hx h.1)),
      miss M hx,miss M hy,ih]

theorem subadd : M.le (total M (union M n X Y) n) (M.add (total M X n) (total M Y n)) := by
  rw [← incl_excl]
  exact M.b8 _ _


/-- The finite family is external. Every piece and the resulting union
are actual strings of the model, even when the interval is nonstandard. -/
theorem finite_cover {α : Type*} (l : List α) (p : α → M.Num → Prop) (a : M.Num)
    (h : ∀ u ∈ l, ∃ X, M.le (total M X n) a ∧ ∀ i, M.lt i n → p u i → M.bit X i) :
    ∃ D, M.le (total M D n) (M.mul a (num M l.length)) ∧
      ∀ u ∈ l, ∀ i, M.lt i n → p u i → M.bit D i := by
  induction l with
  | nil =>
    refine ⟨empty M,?_,by simp⟩
    rw [no_hits M (fun i _ => empty_bits M i)]
    exact M.b9 _
  | cons u l ih =>
    obtain ⟨F,hF,hf⟩ := h u (.head _)
    obtain ⟨G,hG,hg⟩ := ih (fun v hv => h v (.tail _ hv))
    refine ⟨union M n G F,?_,?_⟩
    · rw [List.length_cons,Small.succ,M.b6]
      exact M.le_trans (subadd _ _ _ _) (addMono M hG hF)
    intro v hv i hi hp
    apply (or_iff _ _ _ _ _).mpr
    refine ⟨hi,?_⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · exact .inr (hf i hi hp)
    · exact .inl (hg v hv i hi hp)

def allOnes := (Partial.ones (.var .here)).eval M.toLFPInterp (num1 M n)

theorem all_bits (i : M.Num) (hi : M.lt i n) : M.bit (allOnes M n) i :=
  (M.compStr_bit _ _ _ _).mpr ⟨hi,rfl⟩

theorem full (h : ∀ i, M.lt i n → M.bit X i) : total M X n = n := by
  let φ : OpenFormula [.num,.str] := .eqNum (term (.svar (.there .here)) (.var .here)) (.var .here)
  refine upto M φ (on M X) n (zero M X) ?_
  intro i hi ih
  exact (hit M (h i hi)).trans (congrArg (fun y => M.add y M.one) ih)

theorem cover {α : Type*} (l : List α) (p : α → M.Num → Prop) (a : M.Num)
    (h : ∀ u ∈ l, ∃ X, M.le (total M X n) a ∧ ∀ i, M.lt i n → p u i → M.bit X i)
    (hc : ∀ i, M.lt i n → M.bit X i → ∃ u ∈ l, p u i) :
    M.le (total M X n) (M.mul a (num M l.length)) := by
  obtain ⟨D,hd,hD⟩ := finite_cover M n l p a h
  apply M.le_trans _ hd
  apply mono M
  intro i hi hx
  obtain ⟨u,hu,he⟩ := hc i hi hx
  exact hD u hu i hi he

end Count

end Internal
end FeasibleLowerBounds
