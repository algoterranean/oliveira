module
public import FeasibleLowerBounds.Insert

/-! Iteration of greedy disjoint-petal selection inside every VPV model. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Selection
open Link Petal
variable (M : VPVModel.{u})

abbrev Args := [Sort2.num,.num,.num,.str,.str]
abbrev Stage := Sort2.num :: .str :: Args
abbrev Pair := Sort2.num :: .num :: .num :: Stage

def data (T K : M.Str) (n N t : M.Num) : Context M Args :=
  ScopedEnv.cons n (ScopedEnv.cons N (ScopedEnv.cons t (ScopedEnv.cons T (Count.on M K))))

def idx : LFPNumTerm Stage := .var .here
def marks : LFPStrTerm Stage := .svar (.there .here)
def cols : LFPNumTerm Stage := .var (.there (.there .here))
def rows : LFPNumTerm Stage := .var (.there (.there (.there .here)))
def size : LFPNumTerm Stage := .var (.there (.there (.there (.there .here))))
def table : LFPStrTerm Stage := .svar (.there (.there (.there (.there (.there .here)))))
def core : LFPStrTerm Stage := .svar (.there (.there (.there (.there (.there (.there .here))))))

def loop : Loop Args where
  init := Partial.ones .zero
  step := .compStr (.var .here) insertTest
    (.consNum rows (.consNum (chooseTerm table core marks cols rows size)
      (.consStr marks .nil)))
  cap := .var (.there (.there .here))

def pairFree : Sigma0BFormula Pair :=
  let s : Sub Stage Pair := Sub.lift (fun v => .there (.there (.there v)))
  let v := LFPNumTerm.var (Γ := Pair) .here
  let j := LFPNumTerm.var (Γ := Pair) (.there .here)
  let i := LFPNumTerm.var (Γ := Pair) (.there (.there .here))
  let atRow (r : LFPNumTerm Pair) := Sigma0BFormula.bit (s.strT table)
    (.add (.mul r (s.natT cols)) v)
  .imp (.bit (s.strT marks) i) (.imp (.bit (s.strT marks) j)
    (.imp (.not (.bit (s.strT core) v)) (.imp (atRow i) (.imp (atRow j) (.eqNum i j)))))

def inv : Sigma0BFormula Stage :=
  let s₁ : Sub Stage (.num :: Stage) := Sub.lift (fun v => .there v)
  let s₂ : Sub Stage (.num :: .num :: Stage) := Sub.lift (fun v => .there (.there v))
  let F := flagTerm table rows cols size core
  .and (.eqNum (Count.term marks rows) idx) (.and
    (.bAll rows (.imp (.bit (s₁.strT marks) (.var .here)) (.bit (s₁.strT F) (.var .here))))
    (.bAll rows (.bAll (s₁.natT rows) (.bAll (s₂.natT cols) pairFree))))

variable (T K : M.Str) (n N t : M.Num)

def separate (D : M.Str) := ∀ i, M.lt i N → ∀ j, M.lt j N → ∀ v, M.lt v n →
  M.bit D i → M.bit D j → ¬M.bit K v → M.bit T (coord M n i v) →
    M.bit T (coord M n j v) → i = j

def good (k : M.Num) (D : M.Str) :=
  Count.total M D N = k ∧ selected M T K D n N t ∧ separate M T K n N D

theorem good_iff (k : M.Num) (D : M.Str) :
    Loop.holds M inv (data M T K n N t) k D ↔ good M T K n N t k D := by
  change (Count.total M D N = k ∧
    (∀ i, M.lt i N → M.bit D i → M.bit (flags M T N n t K) i) ∧
    separate M T K n N D) ↔ _
  apply and_congr_right
  intro _
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h i hi hd => ((matches_iff _ _ _ _ _ _ _).mp (h i hi hd)).2,
    fun h i hi hd => (matches_iff _ _ _ _ _ _ _).mpr ⟨hi,h i hi hd⟩⟩

def choose (P : M.Num) := loop.value M (data M T K n N t) P

def greedyTerm (X U : LFPStrTerm Γ) (w h k p : LFPNumTerm Γ) : LFPStrTerm Γ :=
  .limRec loop.init loop.step loop.cap p
    (.consNum w (.consNum h (.consNum k (.consStr X (.consStr U .nil)))))

theorem greedyTerm_spec (X U : LFPStrTerm Γ) (w h k p : LFPNumTerm Γ) (ρ : Context M Γ) :
    (greedyTerm X U w h k p).eval M.toLFPInterp ρ =
      choose M (X.eval M.toLFPInterp ρ) (U.eval M.toLFPInterp ρ)
        (w.eval M.toLFPInterp ρ) (h.eval M.toLFPInterp ρ)
        (k.eval M.toLFPInterp ρ) (p.eval M.toLFPInterp ρ) := rfl

theorem update (k : M.Num) (D : M.Str) :
    loop.update M (data M T K n N t) k D =
      extend M D N (firstFree M T K D n N t) := rfl


theorem start : good M T K n N t M.zero (loop.init.eval M.toLFPInterp (data M T K n N t)) := by
  let Y := loop.init.eval M.toLFPInterp (data M T K n N t)
  have hy : M.len Y = M.zero := Partial.length_ones M .zero (data M T K n N t)
  have empty (i) : ¬ M.bit Y i := by
    intro hb
    have hl := M.l1 _ _ hb
    rw [hy] at hl
    exact ltZero _ _ hl
  exact ⟨Count.no_hits M fun i _ => empty i,
    fun i _ hi => (empty i hi).elim,fun i _ _ _ _ _ hi => (empty i hi).elim⟩


theorem grow (D : M.Str) (k a : M.Num) (hg : good M T K n N t k D)
    (ha : M.lt a N) (hf : fits M T n a t K) (hn : ¬M.bit D a)
    (hsep : ∀ j, M.lt j N → M.bit D j → ∀ v, M.lt v n → ¬ M.bit K v →
      M.bit T (coord M n j v) → ¬ M.bit T (coord M n a v)) :
    good M T K n N t (M.add k M.one) (extend M D N a) := by
  refine ⟨(Count.extend M ha hn).trans (congrArg (fun x => M.add x M.one) hg.1),?_,?_⟩
  · intro i hi hd
    rcases ((extend_iff M D N a i).mp hd).2 with hh|rfl
    · exact hg.2.1 i hi hh
    · exact hf
  · intro i hi j hj v hv hd he hk h₁ h₂
    rcases ((extend_iff M D N a i).mp hd).2 with hdi|rfl <;>
      rcases ((extend_iff M D N _ j).mp he).2 with hdj|rfl
    · exact hg.2.2 i hi j hj v hv hdi hdj hk h₁ h₂
    · exact (hsep _ hi hdi v hv hk h₁ h₂).elim
    · exact (hsep _ hj hdj v hv hk h₂ h₁).elim
    · rfl


/-- Internal counterpart of the greedy selection lemma. B is the common
upper bound on the larger links. No enumeration of model elements in
the metatheory is used, even when P is nonstandard. -/
theorem greedy (B r P : M.Num) (ht : M.le t r)
    (gap : M.lt (Count.total M K n) t) (hmax : maximal M T K n N t B)
    (hv : M.lt (M.mul B (M.mul r P)) (count M T N n t K)) :
    good M T K n N t P (choose M T K n N t P) := by
  apply (good_iff M T K n N t _ _).mp
  apply loop.verify M inv (data M T K n N t) P
  · exact (good_iff M T K n N t _ _).mpr (start M T K n N t)
  intro k hk D ih
  have hg := (good_iff M T K n N t k D).mp ih
  obtain ⟨ha,hf,hn,hsep⟩ := Petal.next M T K D n N t B r P ht hg.2.1
    (by rw [hg.1]; exact hk) gap hmax hv
  rw [update]
  constructor
  · apply leFromBits M
    intro i hi
    exact ((extend_iff _ _ _ _ _).mp hi).1
  · exact (good_iff M T K n N t _ _).mpr (grow M T K n N t D k _ hg ha hf hn hsep)

end Selection

end Internal
end FeasibleLowerBounds
