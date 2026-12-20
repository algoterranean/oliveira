module
public import FeasibleLowerBounds.Iteration

/-! The table predicate for one supplied graph. Both simulation directions use actual open formulas. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Observe
open Layer Reduce Link Register

abbrev Test := OpenFormula [.str,.num,.str]
abbrev Stage := Sort2.num :: .str :: Layer.Args

def env : Sub Layer.Args Stage := Sub.lift (fun i => .there (.there i))
def current (q : ℕ) := (prog q).state (.var .here) env
def k := LFPNumTerm.mul (env.natT height) (env.natT n)
def length (q : ℕ) := readTerm k (env.natT height) (current q)
def matrix (q : ℕ) := getTerm k (current q)

def atRow (q : ℕ) : Sub [.str,.num,.str] (.num :: Stage) :=
  let sh : Sub Stage (.num :: Stage) := Sub.lift (fun i => .there i)
  let w := sh.natT (env.natT n)
  let R := rowTerm (sh.strT (matrix q)) w (.var .here)
  Sub.pushS R (Sub.pushN w (Sub.pushS (.svar (.there (.there .here)))
    (Sub.lift (fun i => nomatch i) : Sub [] (.num :: Stage))))

def test (q : ℕ) (φ : Test) : OpenFormula Stage :=
  Matrix.someBelow (length q) ((atRow q).propT φ)

variable (M : VPVModel.{u}) (T : M.Str) (w N r P : M.Num) (q : ℕ) (G : M.Str)

def args (i : M.Num) : Context M Stage :=
  ScopedEnv.cons i (ScopedEnv.cons G (data M T w N r P))

def sees (A : M.Str → Prop) (X : M.Str) (m : M.Num) :=
  ∃ j, M.lt j m ∧ A (row M X w j)

def reading (A : M.Str → Prop) (i : M.Num) :=
  let X := state M T w N r P q i
  sees M w A (Reduce.rows M w N X) (h M w N X)

def represents (φ : Test) (A : M.Str → Prop) :=
  ∀ R, φ.Realize M.toLFPInterp (ScopedEnv.cons R (ScopedEnv.cons w (Count.on M G))) ↔ A R

theorem state_spec (i : M.Num) :
    (current q).eval M.toLFPInterp (args M T w N r P G i) = state M T w N r P q i := by
  have he : env.Matches M.toLFPInterp (args M T w N r P G i) (data M T w N r P) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [current,Loop.state,LFPStrTerm.eval,he.tuple]
  rfl

theorem row_spec (i j : M.Num) :
    (atRow q).Matches M.toLFPInterp (ScopedEnv.cons j (args M T w N r P G i))
      (ScopedEnv.cons (row M (Reduce.rows M w N (state M T w N r P q i)) w j)
        (ScopedEnv.cons w (Count.on M G))) := by
  let sh : Sub Stage (.num :: Stage) := Sub.lift (fun v => .there v)
  let W := sh.natT (env.natT n)
  let R := rowTerm (sh.strT (matrix q)) W (.var .here)
  let ρ := args M T w N r P G i
  let η : Context M (.num :: Stage) := ScopedEnv.cons j ρ
  have hh : (Sub.lift (fun v => nomatch v) : Sub [] (.num :: Stage)).Matches
      M.toLFPInterp η ScopedEnv.empty := ⟨(fun v => nomatch v),(fun v => nomatch v)⟩
  have he : sh.Matches M.toLFPInterp η ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  have hr : R.eval M.toLFPInterp η =
      row M (Reduce.rows M w N (state M T w N r P q i)) w j := by
    unfold R
    rw [rowTerm_spec,he.evalS,matrix,get_spec]
    unfold ρ
    rw [state_spec]
    rfl
  rw [← hr]
  exact ((hh.pushS (.svar (.there (.there .here)))).pushN W).pushS R

theorem test_spec {φ : Test} {A : M.Str → Prop} (ha : represents M w G φ A) (i : M.Num) :
    (test q φ).Realize M.toLFPInterp (args M T w N r P G i) ↔ reading M T w N r P q A i := by
  rw [test,Matrix.someBelow_iff,length,read_spec,state_spec]
  exact exists_congr fun j => and_congr Iff.rfl
    (((row_spec M T w N r P q G i j).realize _).trans (ha _))


variable {A : M.Str → Prop} {φ : Test}

theorem forward (ha : represents M w G φ A)
    (hs : ∀ i, M.lt i N → reading M T w N r P q A i →
      reading M T w N r P q A (M.add i M.one))
    (hb : reading M T w N r P q A M.zero) : reading M T w N r P q A N := by
  have he := test_spec M T w N r P q G ha
  apply (he _).mp
  exact upto M (test q φ) (ScopedEnv.cons G (data M T w N r P)) N ((he _).mpr hb)
    (fun i hi h => (he _).mpr (hs i hi ((he _).mp h)))

theorem backward (ha : represents M w G φ A)
    (hs : ∀ i, M.lt i N → reading M T w N r P q A (M.add i M.one) →
      reading M T w N r P q A i)
    (hb : reading M T w N r P q A N) : reading M T w N r P q A M.zero := by
  by_contra h0
  have he := test_spec M T w N r P q G ha
  apply (he N).not.mp _ hb
  exact upto M (.not (test q φ)) (ScopedEnv.cons G (data M T w N r P)) N ((he _).not.mpr h0)
    (fun i hi h => (he _).not.mpr (mt (hs i hi) ((he _).not.mp h)))

theorem reading_zero (hs : M.le (M.len T) (M.mul N w)) :
    reading M T w N r P q A M.zero ↔ sees M w A T N := by
  have he : state M T w N r P q M.zero = put M (M.mul N w) N T :=
    (prog q).base M (data M T w N r P)
  simp only [reading,he,Reduce.rows,h,get_put M _ _ _ hs,read_put M _ N N _ (reflN M N)]

section
open Compact
variable (Y D : M.Str)

theorem to_replacement (hy : M.le (M.len Y) w)
    (hs : ∀ j, M.lt j N → M.bit D j → A (row M T w j) → A Y)
    (hb : sees M w A T N) :
    sees M w A (replace M w N T Y D) (Compact.height M w N T Y D) := by
  obtain ⟨j,hj,hb⟩ := hb
  have finish : A Y → sees M w A (replace M w N T Y D) (Compact.height M w N T Y D) :=
    fun h => ⟨last M w N T Y D,succN M _,by rw [rowLast M w N T Y D hy]; exact h⟩
  by_cases hd : M.bit D j
  · exact finish (hs j hj hd hb)
  by_cases he : row M T w j = Y
  · exact finish (he ▸ hb)
  have hk := (keep_iff M w N T Y D j).mpr ⟨hj,hd,he⟩
  refine ⟨_,(M.b11 _ _).mp (before_last M w N T Y D hk).1,?_⟩
  rw [rowKept M w N T Y D hk]
  exact hb

theorem from_replacement (hy : M.le (M.len Y) w)
    (hs : A Y → sees M w A T N)
    (hb : sees M w A (replace M w N T Y D) (Compact.height M w N T Y D)) :
    sees M w A T N := by
  obtain ⟨j,hj,hb⟩ := hb
  rcases source M w N T Y D hy hj with ⟨_,he⟩|⟨i,hi,_,_,he⟩
  · exact hs (he ▸ hb)
  · exact ⟨i,hi,he ▸ hb⟩

end


open Family Layers
variable (hr : r = Descent.shift M M.zero q) (hp : M.lt M.one P)
  (ht : regular M T w N r) (hs : M.le (M.len T) (M.mul N w))

def view (A : M.Str → Prop) (X : M.Str) := sees M w A (Reduce.rows M w N X) (h M w N X)

theorem short (hx : ¬clear M T w N r P q) : M.le (M.len (R M T w N r P q)) w := by
  rcases norm_eq M T w N r P q with ⟨_,he⟩|⟨_,he⟩
  · have hl : M.len (Count.empty M) = M.zero := Partial.length_ones M .zero ScopedEnv.empty
    rw [he,hl]
    exact M.b9 _
  rw [he]
  exact core_short M T w N r P q hx

include hr hp in
theorem active_view (i : M.Num) (X : M.Str)
    (hv : valid M w N r P q i X) (hx : ¬done M w N r P q X) :
    let S := Reduce.rows M w N X
    let m := h M w N X
    view M w N A (update M T w N r P q i X) ↔
      sees M w A (result M S w m r P q) (newN M S w m r P q) := by
  let S := Reduce.rows M w N X
  let m := h M w N X
  let Y := result M S w m r P q
  let a := newN M S w m r P q
  have ha : M.le a N := M.le_trans
    (Family.step M S w m r P q hr hp hv.2.2.1 hx).1.1 hv.2.1
  have hl : M.le (M.len Y) (M.mul N w) :=
    M.le_trans (Compact.length M _ _ _ _ _) (mulMonoR M ha w)
  have he := active M T w N r P q i hx
  change update M T w N r P q i X = put M (M.mul N w) a Y at he
  rw [he]
  simp only [view,Reduce.rows,h,read_put M _ _ _ _ ha,get_put M _ _ _ hl]
  rfl

include hr hp ht hs in
theorem transition (i : M.Num) :
    reading M T w N r P q A (M.add i M.one) ↔
    view M w N A (update M T w N r P q i (state M T w N r P q i)) := by
  unfold reading
  rw [state_succ M T w N r P q hr hp ht hs]
  rfl


end Observe

end Internal
end FeasibleLowerBounds
