module
public import FeasibleLowerBounds.SignedEnumeration

/-! Canonical raw DNF for an unbounded disjunction of local predicates. No truth-table witness or duplicate-freeness promise is required. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

structure Children (Γ : List Sort2) where
  width : LFPNumTerm Γ
  count : LFPNumTerm Γ
  support : LFPStrTerm (.num :: Γ)
  accepts : OpenFormula (.str :: .num :: Γ)

namespace Children
open Weighted.Data (shift shift_matches)
open Digit
variable (c : Children Γ) (q : ℕ)

def index := divTerm (shift.natT c.count) (literal (2^q)) (.var .here)
def word := remTerm (shift.natT c.count) (literal (2^q)) (.var .here)
def args := Batch.slotAt (c.index q)
def sample := Cube.sampleTerm (shift.natT c.width) ((c.args q).strT c.support) q (c.word q)

def rows : Candidates Γ where
  width := Project.laneTerm c.width
  cap := .mul c.count (literal (2^q))
  value := Cube.term (shift.natT c.width) ((c.args q).strT c.support) (c.sample q)
  take := ((c.args q).pushS (c.sample q)).propT c.accepts

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => c.width.eval E ρ
local notation "n" => c.count.eval E ρ
local notation "k" => num M (2^q)
local notation "η" => fun i => (ScopedEnv.cons i ρ : Context M (Sort2.num :: Γ))
local notation "S" => fun i => c.support.eval E (η i)
local notation "C" => rows c q
local notation "d" => Digit.div M n k
local notation "e" => Digit.rem M n k
local notation "Z" => fun a => Cube.sample M w (S (d a)) q (e a)

def eval (i : M.Num) (X : M.Str) := c.accepts.Realize E (ScopedEnv.cons X (η i))
def valid := ∀ i, M.lt i n → M.le (Count.total M (S i) w) (num M q) ∧
  ∀ X Y, Cube.same M w (S i) X Y → (c.eval M ρ i X ↔ c.eval M ρ i Y)

theorem cap : Candidates.n C M ρ = M.mul n k := by
  simp only [Candidates.n,rows,LFPNumTerm.eval,literal_spec]

theorem width_spec : Candidates.w C M ρ = Project.lanes M w := by
  simp only [Candidates.w,rows,Project.laneTerm,LFPNumTerm.eval,literal_spec,Project.lanes]

theorem arg_spec (a : M.Num) : (c.args q).Matches E (η a) (η (d a)) := by
  have h := (shift_matches M ρ a).pushN (c.index q)
  simp only [index,div_spec,literal_spec,(shift_matches M ρ a).evalN] at h
  exact h

theorem sample_spec (a : M.Num) : (c.sample q).eval E (η a) = Z a := by
  simp only [sample,Cube.sample_spec,(arg_spec M c q ρ a).evalS,word,rem_spec,
    (shift_matches M ρ a).evalN,literal_spec]
  rfl

theorem row_spec (a : M.Num) :
    Candidates.atPos C M ρ a = Cube.make M w (S (d a)) (Z a) := by
  simp only [Candidates.atPos,rows,Cube.term_spec,(arg_spec M c q ρ a).evalS,
    (shift_matches M ρ a).evalN,sample_spec]

theorem accepts_iff (a : M.Num) : Candidates.ok C M ρ a ↔ c.eval M ρ (d a) (Z a) := by
  have h := (arg_spec M c q ρ a).pushS (c.sample q)
  rw [sample_spec] at h
  exact h.realize _

theorem fits : Candidates.fits C M ρ := by
  intro a _ _
  rw [row_spec,width_spec]
  exact M.compStr_len_le _ _ _

theorem packed (hv : c.valid M q ρ) :
    M.le (Candidates.h C M ρ) (M.mul n k) ∧
      History.valid M w (Candidates.h C M ρ) (Candidates.table C M ρ) q := by
  refine ⟨?_,PackSigned.valid M C ρ w q (fits M c q ρ) (width_spec M c q ρ) ?_⟩
  · rw [← cap M c q ρ]
    exact Count.bounded M _ _
  intro a ha _
  rw [cap] at ha
  rw [row_spec,width_spec]
  exact ⟨M.le_trans (Cube.small ..) (hv _ (Digit.split M n k a ha).1).1,Cube.coherent M _ _ _⟩

theorem exact (hv : c.valid M q ρ) (X : M.Str) :
    SignedReduce.Value.dnf M (Project.lanes M w) (Candidates.h C M ρ) (Candidates.table C M ρ)
      (Fill.truth M w X) ↔ ∃ i, M.lt i n ∧ c.eval M ρ i X := by
  have he := Candidates.exact_rows C M ρ (fits M c q ρ)
    (SignedReduce.Value.holds M (Project.lanes M w) (Fill.truth M w X))
  rw [width_spec,cap] at he
  apply he.trans
  constructor
  · rintro ⟨a,ha,hh,hx⟩
    rw [row_spec,Cube.holds] at hx
    have hi := (Digit.split M n k a ha).1
    exact ⟨_,hi,((hv _ hi).2 _ _ hx).mp ((accepts_iff M c q ρ a).mp hh)⟩
  rintro ⟨i,hi,hx⟩
  obtain ⟨j,hj,hs⟩ := Cube.enumerate M w (S i) q (hv i hi).1 X
  obtain ⟨hd,hm⟩ := Digit.decode M n k hi hj
  refine ⟨_,Raw.address M hi hj,?_⟩
  simp only [accepts_iff,row_spec,hd,hm,Cube.holds]
  exact ⟨((hv _ hi).2 _ _ hs).mpr hx,hs⟩

end Children


end FeasibleLowerBounds.Internal.Restriction
