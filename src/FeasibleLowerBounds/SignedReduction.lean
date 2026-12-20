module
public import FeasibleLowerBounds.SignedPetalProof

/-! Find a maximal violation and keep the original signed core, including a singleton. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace SignedReduce
open Link Layer Layers
def regular (T : M.Str) (w N : M.Num) (q : ℕ) :=
  uniqueRows M T N w ∧ ∀ i, M.lt i N →
    M.le (Link.width M T w i) (num M q)

def check (q : ℕ) : Sigma0BFormula Layer.Args :=
  let s₁ : Sub Layer.Args (.num :: Layer.Args) := Sub.lift (fun v => .there v)
  let s₂ : Sub Layer.Args (.num :: .num :: Layer.Args) :=
    Sub.lift (fun v => .there (.there v))
  let X := s₂.strT table
  let w := s₂.natT n
  let i := LFPNumTerm.var (Γ := .num :: .num :: Layer.Args) (.there .here)
  let j := LFPNumTerm.var (Γ := .num :: .num :: Layer.Args) .here
  let c := Count.term (rowTerm (s₁.strT table) (s₁.natT n) (.var .here)) (s₁.natT n)
  .and (.bAll height (.bAll (s₁.natT height)
    (.imp (.eqStr (rowTerm X w i) (rowTerm X w j)) (.eqNum i j))))
    (.bAll height (.leNum c (literal q)))

variable (T : M.Str) (w N r P : M.Num)

theorem check_iff (q : ℕ) :
    (check q).Realize M.toLFPInterp (data M T w N r P) ↔ regular M T w N q := by
  refine and_congr ?_ ?_
  · change (∀ i, M.lt i N → ∀ j, M.lt j N → row M T w i = row M T w j → i = j) ↔ _
    constructor
    · intro h i hi j hj eqn
      apply h i hi j hj
      apply Compact.row_ext M w (Compact.row_short _ _ _ _) (Compact.row_short _ _ _ _)
      intro v hv
      rw [entry,entry,eqn v hv]
    · intro h i hi j hj eqn
      apply h i hi j hj
      intro v hv
      have he := congrArg (fun X => M.bit X v) eqn
      simpa only [entry,and_iff_right hv] using iff_of_eq he

  · exact forall_congr' fun i => imp_congr_right fun _ => by
      rw [Sigma0BFormula.Realize,literal_spec]
      rfl

def petals (j d : ℕ) := SignedPetals.greedyTerm table (core j d) n height (amount j d) need
def U (q : ℕ) := Family.U M T w N r P q
def D (q : ℕ) := run M T w N r P (pick petals (layers q))
def result (q : ℕ) := Compact.replace M w N T (U M T w N r P q) (D M T w N r P q)
def newN (q : ℕ) := Compact.height M w N T (U M T w N r P q) (D M T w N r P q)

/-- The search rank field carries twice the width. The layer list and
the well-formedness test still use the original width q. -/
theorem extract (q : ℕ) (hr : r = M.mul (num M 2) (num M q)) (hu : uniqueRows M T N w)
    (h : ¬Family.clear M T w N r P q) :
    ∃ t, M.le t (num M q) ∧ M.lt (Count.total M (U M T w N r P q) w) t ∧
      SignedPetals.good M T (U M T w N r P q) w N t P (D M T w N r P q) := by
  obtain ⟨⟨j,d⟩,hj,hb,he⟩ := pick_some M T w N r P _ h
  have ht : M.le (size M j d) (num M q) := by
    rw [size_eq]
    exact (Small.le_iff M).mpr (mem_layers.mp hj)
  obtain ⟨hsize,hbig⟩ := (detect M T w N r P j d).mp hb
  obtain ⟨k,_,hs,hm,hv⟩ := walk_spec M T w N (size M j d) _ hu d _
    (by rw [hsize]; rfl) hbig
  have hg := shift_lt M (Count.total M (walk M T w N (size M j d) (M.mul r P) d
    (run M T w N r P (key j d))) w) k
  rw [hs] at hg
  have hi : M.mul r P = M.mul (num M 2) (M.mul (num M q) P) := by rw [hr,mulAssoc]
  have hv' := hv
  conv at hv' => lhs; rhs; rw [hi]
  unfold U D Family.U
  rw [he core,he petals]
  have hp : run M T w N r P (petals j d) =
      SignedPetals.choose M T (run M T w N r P (core j d)) w N (size M j d) P := by
    rw [run,petals,SignedPetals.greedyTerm_spec,amount_spec]
    rfl
  rw [hp,core_eq]
  exact ⟨_,ht,hg,SignedPetals.greedy M T _ w N _ _ _ _ ht hg hm hv'⟩

theorem step (q : ℕ) (hr : r = M.mul (num M 2) (num M q)) (hp : M.lt M.one P)
    (ht : regular M T w N q) (h : ¬Family.clear M T w N r P q) :
    M.lt (newN M T w N r P q) N ∧
    regular M (result M T w N r P q) w (newN M T w N r P q) q := by
  obtain ⟨t,hle,hgap,hg⟩ := extract M T w N r P q hr ht.1 h
  have hu : M.le (M.len (U M T w N r P q)) w := Family.core_short M T w N r P q h
  refine ⟨Compact.decrease M w N T _ _ (by rw [hg.1]; exact hp),
    Compact.unique M w N T _ _ hu ht.1,?_⟩
  intro j hj
  change M.lt j (Compact.height M w N T (U M T w N r P q) (D M T w N r P q)) at hj
  rcases Compact.source M w N T _ _ hu hj with ⟨_,he⟩|⟨i,hi,_,_,he⟩
  · unfold Link.width result
    rw [he]
    exact M.le_trans hgap.1 hle
  · unfold Link.width result
    rw [he]
    exact ht.2 i hi

end SignedReduce

end FeasibleLowerBounds.Internal.Restriction
