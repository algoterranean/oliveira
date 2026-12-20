module
public import FeasibleLowerBounds.SearchKeys

/-! A violation in a fixed layer suffices. No key, maximality witness or petal positions need be supplied. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Layer
open Descent Link

abbrev Args := [Sort2.num,.num,.num,.num,.str]
def n : LFPNumTerm Args := .var .here
def height : LFPNumTerm Args := .var (.there .here)
def rank : LFPNumTerm Args := .var (.there (.there .here))
def need : LFPNumTerm Args := .var (.there (.there (.there .here)))
def table : LFPStrTerm Args := .svar (.there (.there (.there (.there .here))))

def plus (a : LFPNumTerm Γ) : ℕ → LFPNumTerm Γ
  | 0 => a
  | j+1 => .add (plus a j) .one

def amount (j d : ℕ) := plus (Γ := Args) (plus .zero j) d
def bound (d : ℕ) := powTerm (.mul rank need) d

def bad (j d : ℕ) : OpenFormula (.str :: Args) :=
  let s : Sub Args (.str :: Args) := Sub.lift (fun v => .there v)
  let K : LFPStrTerm (.str :: Args) := .svar .here
  let m := countTerm (s.strT table) K (s.natT n) (s.natT height) (s.natT (amount j d))
  .and (.eqNum (Count.term K (s.natT n)) (plus .zero j))
    (.not (.leNum m (s.natT (bound d))))

def key (j d : ℕ) := Search.applyTerm (bad j d) j n (Partial.ones .zero)
def core (j d : ℕ) := walkTerm table n height (amount j d) (.mul rank need) d (key j d)
def petals (j d : ℕ) := Selection.greedyTerm table (core j d) n height (amount j d) need

variable (M : VPVModel.{u})

theorem plus_spec (a : LFPNumTerm Γ) (j : ℕ) (ρ : Context M Γ) :
    (plus a j).eval M.toLFPInterp ρ = shift M (a.eval M.toLFPInterp ρ) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun x => M.add x M.one) ih

variable (T : M.Str) (w N r P : M.Num)
def data : Context M Args :=
  ScopedEnv.cons w (ScopedEnv.cons N (ScopedEnv.cons r (ScopedEnv.cons P (Count.on M T))))

def size (j d : ℕ) := shift M (shift M M.zero j) d

def violates (j d : ℕ) (K : M.Str) :=
  Count.total M K w = shift M M.zero j ∧
  M.lt (pow M (M.mul r P) d) (count M T N w (size M j d) K)

theorem amount_spec (j d : ℕ) :
    (amount j d).eval M.toLFPInterp (data M T w N r P) = size M j d := by
  rw [amount,plus_spec,plus_spec]; rfl

theorem bad_iff (j d : ℕ) (K : M.Str) :
    Search.holds M (data M T w N r P) (bad j d) K ↔ violates M T w N r P j d K := by
  have hm : (Sub.lift (fun v => .there v) : Sub Args (.str :: Args)).Matches M.toLFPInterp
      (ScopedEnv.cons K (data M T w N r P)) (data M T w N r P) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [Search.holds,bad,OpenFormula.Realize,countTerm,Count.term_spec,flagTerm_spec,
    hm.evalN,hm.evalS,plus_spec,amount_spec,bound,powTerm_spec]
  refine and_congr Iff.rfl ⟨fun h => notLe M h,fun h hn => h.2 (M.b7 _ _ h.1 hn)⟩


theorem empty_eval (ρ : Context M Γ) :
    (Partial.ones (Γ := Γ) .zero).eval M.toLFPInterp ρ = Count.empty M := rfl

def run (a : LFPStrTerm Args) := a.eval M.toLFPInterp (data M T w N r P)

def existsBad (j d : ℕ) :=
  ∃ K, M.le (M.len K) w ∧ violates M T w N r P j d K

theorem key_bound (j d : ℕ) : M.le (M.len (run M T w N r P (key j d))) w := by
  rw [run,key,Search.applyTerm_spec,empty_eval]
  have hl : M.len (Count.empty M) = M.zero := Partial.length_ones M .zero ScopedEnv.empty
  exact Search.short M _ _ _ _ _ (hl.symm ▸ M.b9 _)

theorem detect (j d : ℕ) :
    existsBad M T w N r P j d ↔
      violates M T w N r P j d (run M T w N r P (key j d)) := by
  refine ⟨?_,fun h => ⟨_,key_bound M T w N r P j d,h⟩⟩
  rintro ⟨K,hl,hK⟩
  apply (bad_iff M T w N r P j d _).mp
  rw [run,key,Search.applyTerm_spec,empty_eval]
  exact Search.from_empty M _ w _ K j hl hK.1.symm ((bad_iff M T w N r P j d K).mpr hK)

theorem core_eq (j d : ℕ) : run M T w N r P (core j d) =
    walk M T w N (size M j d) (M.mul r P) d (run M T w N r P (key j d)) := by
  rw [run,core,walkTerm_spec,amount_spec]
  rfl

theorem petals_eq (j d : ℕ) : run M T w N r P (petals j d) =
    Selection.choose M T (run M T w N r P (core j d)) w N (size M j d) P := by
  rw [run,petals,Selection.greedyTerm_spec,amount_spec]
  rfl

/-- The number of key positions j and the gap d are fixed externally.
All inputs and both outputs of the construction are internal. -/
theorem extract (j d : ℕ) (unique : uniqueRows M T N w)
    (ht : M.le (size M j d) r) (badKey : existsBad M T w N r P j d) :
    let U := run M T w N r P (core j d)
    let D := run M T w N r P (petals j d)
    M.lt (Count.total M U w) (size M j d) ∧
      Selection.good M T U w N (size M j d) P D := by
  obtain ⟨hsize,hbig⟩ := (detect M T w N r P j d).mp badKey
  simp only [petals_eq,core_eq]
  exact from_violation M T w N _ unique r P ht d _ (by rw [hsize]; rfl) hbig

end Layer

end Internal
end FeasibleLowerBounds
