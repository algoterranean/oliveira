module
public import FeasibleLowerBounds.SignedFrame

/-! For every wire, build the distinct raw DNF of the incoming signed disjunction from the preceding local supports. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Frame
open Weighted.Data (shift shift_matches)
variable (F : Frame Γ) (D : Network Γ) (j q : ℕ)

def arguments : Sub Γ (.str :: .num :: .num :: Γ) :=
  Sub.lift (fun i => .there (.there (.there i)))

def link : Sub (.num :: Γ) (.num :: .num :: Γ) :=
  Sub.pushN (.var .here) (Sub.lift (fun i => .there (.there i)))

def children : Children (.num :: Γ) where
  width := shift.natT D.width
  count := shift.natT D.wires
  support := link.strT F.support
  accepts :=
    let σ := arguments (Γ := Γ)
    let i := LFPNumTerm.var (Γ := .str :: .num :: .num :: Γ) (.there (.there .here))
    let a := LFPNumTerm.var (Γ := .str :: .num :: .num :: Γ) (.there .here)
    let Z := Patch.term (σ.natT D.width) (σ.strT F.active) (σ.strT F.preset) (.svar .here)
    D.acceptTest σ i a (D.compile j σ a Z)

def tables : Bundle.Tables Γ :=
  let c := (children F D j).rows q
  ⟨c.height,c.packed⟩

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => D.width.eval E ρ
local notation "s" => D.wires.eval E ρ
local notation "A" => F.active.eval E ρ
local notation "X" => F.preset.eval E ρ
local notation "η" => fun i => (ScopedEnv.cons i ρ : Context M (Sort2.num :: Γ))
local notation "C" => children F D j
local notation "J" => tables F D j q
local notation "n" => fun i => LFPNumTerm.eval E (Bundle.Tables.height J) (η i)
local notation "T" => fun i => LFPStrTerm.eval E (Bundle.Tables.table J) (η i)

theorem child_eval (i a : M.Num) (Z : M.Str) :
    Children.eval M C (η i) a Z ↔
    D.accept M ρ i a (D.run M ρ j a (Patch.set M w A X Z)) := by
  have h : (arguments (Γ := Γ)).Matches E (ScopedEnv.cons Z (ScopedEnv.cons a (η i))) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  rw [Children.eval,children,Network.accept_iff M D ρ h,Network.compile_iff M D ρ _ h,
    Patch.term_spec,h.evalN,h.evalS,h.evalS]
  rfl

theorem child_valid (hv : F.invariant M D ρ j q) (i : M.Num) : Children.valid M C q (η i) := by
  intro a ha
  have h : (link (Γ := Γ)).Matches E (ScopedEnv.cons a (η i)) (η a) :=
    ⟨fun v => by cases v <;> rfl,fun v => by cases v; rfl⟩
  change M.lt a ((shift.natT D.wires).eval E (η i)) at ha
  rw [(shift_matches M ρ i).evalN] at ha
  have he : (Children.support C).eval E (ScopedEnv.cons a (η i)) = F.relevant M ρ a :=
    h.evalS F.support
  have hw : (Children.width C).eval E (η i) = w := (shift_matches M ρ i).evalN _
  simp only [he,hw]
  refine ⟨(hv.2 a ha).1,?_⟩
  intro Z Z' hh
  rw [child_eval,child_eval]
  exact and_congr Iff.rfl (Network.toggle_congr ((hv.2 a ha).2 Z Z' hh))

theorem well (hv : F.invariant M D ρ j q) :
    Bundle.valid M J D.width D.wires (Schedule.height D.width D.wires q) q ρ := by
  intro i _
  have h := Children.packed M C q (η i) (child_valid M F D j q ρ hv i)
  have hw : (Children.width C).eval E (η i) = w := (shift_matches M ρ i).evalN _
  have hs : (Children.count C).eval E (η i) = s := (shift_matches M ρ i).evalN _
  rw [hw,hs] at h
  rw [Schedule.height_spec]
  exact ⟨M.le_trans h.1 (mulMonoR M (by rw [addComm]; exact M.b8 _ _) _),h.2⟩

theorem raw (hv : F.invariant M D ρ j q) (i : M.Num) (Z : M.Str) :
    SignedReduce.Value.dnf M (Project.lanes M w) (n i) (T i) (Fill.truth M w Z) ↔
    ∃ a, M.lt a s ∧ D.accept M ρ i a (D.run M ρ j a (Patch.set M w A X Z)) := by
  have h := Children.exact M C q (η i) (child_valid M F D j q ρ hv i) Z
  have hw : (Children.width C).eval E (η i) = w := (shift_matches M ρ i).evalN _
  have hs : (Children.count C).eval E (η i) = s := (shift_matches M ρ i).evalN _
  rw [hw,hs] at h
  exact h.trans (exists_congr fun a => and_congr Iff.rfl (child_eval M F D j ρ i a Z))

end Frame


end FeasibleLowerBounds.Internal.Restriction
