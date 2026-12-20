module
public import FeasibleLowerBounds.Compact

/-! Well-formed gate families as a bounded formula. A compression preserves the formula and decreases the height. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Family
open Link Descent Layer Layers
variable (M : VPVModel.{u})

def regular (T : M.Str) (w N r : M.Num) :=
  uniqueRows M T N w ∧ ∀ i, M.lt i N →
    M.le (width M T w i) r ∧ width M T w i ≠ M.one

def check : Sigma0BFormula Layer.Args :=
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
    (.bAll height (.and (.leNum c (s₁.natT rank)) (.not (.eqNum c .one))))

variable (T : M.Str) (w N r P : M.Num)

theorem check_iff :
    check.Realize M.toLFPInterp (data M T w N r P) ↔ regular M T w N r := by
  refine and_congr ?_ Iff.rfl
  change (∀ i, M.lt i N → ∀ j, M.lt j N → row M T w i = row M T w j → i = j) ↔ _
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

theorem walk_short (a b : M.Num) (d : ℕ) (K : M.Str) (hk : M.le (M.len K) w) :
    M.le (M.len (walk M T w N a b d K)) w := by
  induction d generalizing K with
  | zero => exact hk
  | succ d ih =>
    simp only [walk]
    by_cases h : M.lt (find M T K w N a (pow M b d)) w
    · rw [Branch.yes M _ _ h]
      exact ih _ (leFromBits M fun _ hv => ((Petal.extend_iff _ _ _ _ _).mp hv).1)
    · rw [Branch.no M _ _ h]
      exact hk

def U (q : ℕ) := run M T w N r P (pick core (layers q))
def D (q : ℕ) := run M T w N r P (pick petals (layers q))
def clear (q : ℕ) := (clean (layers q)).Realize M.toLFPInterp (data M T w N r P)

theorem core_short (q : ℕ) (h : ¬clear M T w N r P q) :
    M.le (M.len (U M T w N r P q)) w := by
  obtain ⟨⟨j,d⟩,_,_,he⟩ := pick_some M T w N r P _ h
  rw [U,he core]
  change M.le (M.len (run M T w N r P (core j d))) w
  rw [core_eq]
  exact walk_short _ _ _ _ _ _ _ _ (key_bound M T w N r P _ _)

def normalize (X : LFPStrTerm Layer.Args) : LFPStrTerm Layer.Args :=
  Branch.cond (.eqNum (Count.term X n) .one) (Partial.ones .zero) X

def R (q : ℕ) := run M T w N r P (normalize (pick core (layers q)))

theorem norm_eq (q : ℕ) :
    (Count.total M (U M T w N r P q) w = M.one ∧ R M T w N r P q = Count.empty M) ∨
    (Count.total M (U M T w N r P q) w ≠ M.one ∧ R M T w N r P q = U M T w N r P q) := by
  let φ := OpenFormula.eqNum (Count.term (pick core (layers q)) n) .one
  by_cases h : Count.total M (U M T w N r P q) w = M.one
  · exact Or.inl ⟨h,Branch.cond_yes M φ (data M T w N r P) _ _ h⟩
  · exact Or.inr ⟨h,Branch.cond_no M φ (data M T w N r P) _ _ h⟩


def result (q : ℕ) := Compact.replace M w N T (R M T w N r P q) (D M T w N r P q)
def newN (q : ℕ) := Compact.height M w N T (R M T w N r P q) (D M T w N r P q)

theorem step (q : ℕ) (hr : r = shift M M.zero q) (hp : M.lt M.one P)
    (ht : regular M T w N r) (h : ¬clear M T w N r P q) :
    M.lt (newN M T w N r P q) N ∧
    regular M (result M T w N r P q) w (newN M T w N r P q) r := by
  obtain ⟨t,hle,hgap,hg,_⟩ := Layers.extract M T w N r P q hr ht.1 h
  have hd : Count.total M (D M T w N r P q) N = P := hg.1
  have hu : M.lt (Count.total M (U M T w N r P q) w) t := hgap
  have hb : M.le (M.len (R M T w N r P q)) w ∧
      M.le (Count.total M (R M T w N r P q) w) r ∧
      Count.total M (R M T w N r P q) w ≠ M.one := by
    rcases norm_eq M T w N r P q with ⟨_,he⟩|⟨hn,he⟩
    · have hl : M.len (Count.empty M) = M.zero := Partial.length_ones M .zero ScopedEnv.empty
      rw [he,hl,Count.no_hits M (fun i _ => Count.empty_bits M i)]
      exact ⟨M.b9 _,M.b9 _,(by have hh := succN M M.zero; rw [zeroAdd] at hh; exact hh.2)⟩
    · rw [he]
      exact ⟨core_short M T w N r P q h,M.le_trans hu.1 hle,hn⟩
  refine ⟨Compact.decrease M w N T _ _ (by rw [hd]; exact hp),
    Compact.unique M w N T _ _ hb.1 ht.1,?_⟩
  intro j hj
  change M.lt j (Compact.height M w N T (R M T w N r P q) (D M T w N r P q)) at hj
  rcases Compact.source M w N T _ _ hb.1 hj with ⟨_,he⟩|⟨i,hi,_,_,he⟩
  · unfold width result
    rw [he]
    exact hb.2
  · unfold width result
    rw [he]
    exact ht.2 i hi

end Family

end Internal
end FeasibleLowerBounds
