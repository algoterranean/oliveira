module
public import FeasibleLowerBounds.SignedIncidence

/-! The signed variant of Selection.lean. The open loop invariant enforces variable-disjointness across different selected rows. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace SignedPetals
open Link Petal Selection

def chooseTerm (X U S : LFPStrTerm Γ) (w h k : LFPNumTerm Γ) : LFPNumTerm Γ :=
  let W := Incidence.blockedTerm w U (usedTerm X U S w h)
  .minNum (.var (.there .here)) freeTest.toOpen
    (.consNum w (.consNum h (.consStr (flagTerm X h w k U) (.consStr W (.consStr X .nil)))))

def loop : Loop Selection.Args where
  init := Partial.ones .zero
  step := .compStr (.var .here) insertTest
    (.consNum Selection.rows (.consNum (chooseTerm table core marks cols Selection.rows size)
      (.consStr marks .nil)))
  cap := .var (.there (.there .here))

abbrev Quad := Sort2.num :: Pair

def pairFree : Sigma0BFormula Quad :=
  let s : Sub Stage Quad := Sub.lift (fun v => .there (.there (.there (.there v))))
  let b := LFPNumTerm.var (Γ := Quad) .here
  let a := LFPNumTerm.var (Γ := Quad) (.there .here)
  let j := LFPNumTerm.var (Γ := Quad) (.there (.there .here))
  let i := LFPNumTerm.var (Γ := Quad) (.there (.there (.there .here)))
  let w := s.natT cols
  let atRow (r v : LFPNumTerm Quad) := Sigma0BFormula.bit (s.strT table) (.add (.mul r w) v)
  let proj (v : LFPNumTerm Quad) := Digit.divTerm w (literal 2) v
  .imp (.bit (s.strT marks) i) (.imp (.bit (s.strT marks) j)
    (.imp (.not (.bit (s.strT core) a)) (.imp (atRow i a)
      (.imp (.not (.bit (s.strT core) b)) (.imp (atRow j b)
        (.imp (.eqNum (proj a) (proj b)) (.eqNum i j)))))))

def inv : Sigma0BFormula Stage :=
  let s₁ : Sub Stage (.num :: Stage) := Sub.lift (fun v => .there v)
  let s₂ : Sub Stage (.num :: .num :: Stage) := Sub.lift (fun v => .there (.there v))
  let s₃ : Sub Stage Pair := Sub.lift (fun v => .there (.there (.there v)))
  let F := flagTerm table Selection.rows cols size core
  .and (.eqNum (Count.term marks Selection.rows) idx) (.and
    (.bAll Selection.rows (.imp (.bit (s₁.strT marks) (.var .here)) (.bit (s₁.strT F) (.var .here))))
    (.bAll Selection.rows (.bAll (s₁.natT Selection.rows) (.bAll (s₂.natT cols) (.bAll (s₃.natT cols) pairFree)))))

variable (T K : M.Str) (n N t : M.Num)

def separate (D : M.Str) := ∀ i, M.lt i N → ∀ j, M.lt j N →
  ∀ a, M.lt a n → ∀ b, M.lt b n → M.bit D i → M.bit D j →
    ¬M.bit K a → M.bit T (coord M n i a) → ¬M.bit K b → M.bit T (coord M n j b) →
    Incidence.varOf M n a = Incidence.varOf M n b → i = j

def good (k : M.Num) (D : M.Str) :=
  Count.total M D N = k ∧ selected M T K D n N t ∧ separate M T K n N D

theorem good_iff (k : M.Num) (D : M.Str) :
    Loop.holds M inv (Selection.data M T K n N t) k D ↔ good M T K n N t k D := by
  change (Count.total M D N = k ∧
    (∀ i, M.lt i N → M.bit D i → M.bit (flags M T N n t K) i) ∧
    separate M T K n N D) ↔ _
  apply and_congr_right
  intro _
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h i hi hd => ((matches_iff _ _ _ _ _ _ _).mp (h i hi hd)).2,
    fun h i hi hd => (matches_iff _ _ _ _ _ _ _).mpr ⟨hi,h i hi hd⟩⟩

def choose (P : M.Num) := loop.value M (Selection.data M T K n N t) P

def greedyTerm (X U : LFPStrTerm Γ) (w h k p : LFPNumTerm Γ) : LFPStrTerm Γ :=
  .limRec loop.init loop.step loop.cap p
    (.consNum w (.consNum h (.consNum k (.consStr X (.consStr U .nil)))))

theorem greedyTerm_spec (X U : LFPStrTerm Γ) (w h k p : LFPNumTerm Γ) (ρ : Context M Γ) :
    (greedyTerm X U w h k p).eval M.toLFPInterp ρ =
      choose M (X.eval M.toLFPInterp ρ) (U.eval M.toLFPInterp ρ)
        (w.eval M.toLFPInterp ρ) (h.eval M.toLFPInterp ρ)
        (k.eval M.toLFPInterp ρ) (p.eval M.toLFPInterp ρ) := rfl

theorem update (k : M.Num) (D : M.Str) :
    loop.update M (Selection.data M T K n N t) k D =
      extend M D N (Incidence.choose M n K T D N t) := rfl

theorem start : good M T K n N t M.zero (loop.init.eval M.toLFPInterp (Selection.data M T K n N t)) := by
  let Y := loop.init.eval M.toLFPInterp (Selection.data M T K n N t)
  have hy : M.len Y = M.zero := Partial.length_ones M .zero (Selection.data M T K n N t)
  have empty (i) : ¬ M.bit Y i := by
    intro hb
    have hl := M.l1 _ _ hb
    rw [hy] at hl
    exact ltZero _ _ hl
  exact ⟨Count.no_hits M fun i _ => empty i,
    fun i _ hi => (empty i hi).elim,fun i _ _ _ _ _ _ _ hi => (empty i hi).elim⟩

theorem grow (D : M.Str) (k a : M.Num) (hg : good M T K n N t k D)
    (ha : M.lt a N) (hf : fits M T n a t K) (hn : ¬M.bit D a)
    (hsep : ∀ j, M.lt j N → M.bit D j → ∀ v, M.lt v n → ¬ M.bit K v →
      M.bit T (coord M n j v) → ∀ w, M.lt w n → ¬M.bit K w → M.bit T (coord M n a w) →
        Incidence.varOf M n v ≠ Incidence.varOf M n w) :
    good M T K n N t (M.add k M.one) (extend M D N a) := by
  refine ⟨(Count.extend M ha hn).trans (congrArg (fun x => M.add x M.one) hg.1),?_,?_⟩
  · intro i hi hd
    rcases ((extend_iff M D N a i).mp hd).2 with hh|rfl
    · exact hg.2.1 i hi hh
    · exact hf
  · intro i hi j hj v hv w hw hd he hk h₁ hl h₂ e
    rcases ((extend_iff M D N a i).mp hd).2 with hdi|rfl <;>
      rcases ((extend_iff M D N _ j).mp he).2 with hdj|rfl
    · exact hg.2.2 i hi j hj v hv w hw hdi hdj hk h₁ hl h₂ e
    · exact (hsep _ hi hdi v hv hk h₁ w hw hl h₂ e).elim
    · exact (hsep _ hj hdj w hw hl h₂ v hv hk h₁ e.symm).elim
    · rfl

theorem greedy (B r P : M.Num) (ht : M.le t r)
    (gap : M.lt (Count.total M K n) t) (hmax : maximal M T K n N t B)
    (hv : M.lt (M.mul B (M.mul (num M 2) (M.mul r P))) (Link.count M T N n t K)) :
    good M T K n N t P (choose M T K n N t P) := by
  apply (good_iff M T K n N t _ _).mp
  apply loop.verify M inv (Selection.data M T K n N t) P
  · exact (good_iff M T K n N t _ _).mpr (start M T K n N t)
  intro k hk D ih
  have hg := (good_iff M T K n N t k D).mp ih
  obtain ⟨ha,hf,hn,hsep⟩ := Incidence.disjoint M n K T D N t
    (Incidence.next M n K T D N t ht hg.2.1 (by rw [hg.1]; exact hk) hmax hv) gap
  rw [update]
  constructor
  · apply leFromBits M
    intro i hi
    exact ((extend_iff _ _ _ _ _).mp hi).1
  · exact (good_iff M T K n N t _ _).mpr (grow M T K n N t D k _ hg ha hf hn hsep)

end SignedPetals

end FeasibleLowerBounds.Internal.Restriction
