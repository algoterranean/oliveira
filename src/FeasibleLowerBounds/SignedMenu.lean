module
public import FeasibleLowerBounds.SignedScan

/-! Open tests for support size, disjointness within a request and signed satisfaction. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace PolarScan
open Weighted.Data (shift shift_matches)
open Link

def alternatives (w p x : LFPNumTerm Γ) (T : LFPStrTerm Γ) (j : LFPNumTerm Γ) :=
  rowTerm T w (.add (.mul x p) j)

def apart (w : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) : OpenFormula Γ :=
  .not (Matrix.someBelow w (.and (.bit (shift.strT X) (.var .here)) (.bit (shift.strT Y) (.var .here))))

def distinct (w p x : LFPNumTerm Γ) (T : LFPStrTerm Γ) : OpenFormula Γ :=
  let σ : Sub Γ (.num :: .num :: Γ) := Sub.lift (fun v => .there (.there v))
  let a := alternatives (σ.natT w) (σ.natT p) (σ.natT x) (σ.strT T)
  let i := LFPNumTerm.var (Γ := .num :: .num :: Γ) (.there .here)
  let j := LFPNumTerm.var (Γ := .num :: .num :: Γ) .here
  .not (Matrix.someBelow p (Matrix.someBelow (shift.natT p)
    (.and (.not (.eqNum i j)) (.not (apart (σ.natT w) (a i) (a j))))))

def widths (w p x : LFPNumTerm Γ) (T : LFPStrTerm Γ) (q : ℕ) : OpenFormula Γ :=
  let a := alternatives (shift.natT w) (shift.natT p) (shift.natT x) (shift.strT T) (.var .here)
  .not (Matrix.someBelow p (.not (.leNum (Count.term a (shift.natT w)) (literal q))))

def menu (w p n : LFPNumTerm Γ) (T : LFPStrTerm Γ) (q : ℕ) : OpenFormula Γ :=
  .not (Matrix.someBelow n (.not (.and
    (widths (shift.natT w) (shift.natT p) (.var .here) (shift.strT T) q)
    (distinct (shift.natT w) (shift.natT p) (.var .here) (shift.strT T)))))

def served (w p n x : LFPNumTerm Γ) (T Y : LFPStrTerm Γ) : OpenFormula Γ :=
  let a := fun z => alternatives (shift.natT w) (shift.natT p) (shift.natT z) (shift.strT T) (.var .here)
  Matrix.someBelow p (Polarity.agrees (shift.natT w) (literal 2) (shift.strT Y) (a (.add x n)) (a x))

def complete (w p n : LFPNumTerm Γ) (T Y : LFPStrTerm Γ) : OpenFormula Γ :=
  .not (Matrix.someBelow n (.not (served (shift.natT w) (shift.natT p) (shift.natT n)
    (.var .here) (shift.strT T) (shift.strT Y))))

variable (W P N X : LFPNumTerm Γ) (A Z : LFPStrTerm Γ) (q : ℕ) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ
local notation "p" => P.eval E ρ
local notation "n" => N.eval E ρ
local notation "x" => X.eval E ρ
local notation "T" => A.eval E ρ
local notation "Y" => Z.eval E ρ
local notation "F" => Menu.rowAt M w p T x

theorem apart_iff : (apart W A Z).Realize E ρ ↔
    ∀ i, M.lt i w → M.bit T i → ¬ M.bit Y i := by
  simp only [apart,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,
    (shift_matches M ρ _).evalS]
  rfl

theorem distinct_iff : (distinct W P X A).Realize E ρ ↔
    ∀ i j v, M.lt i p → M.lt j p → M.bit (F i) v → M.bit (F j) v → i = j := by
  have h (i j : M.Num) :
      (Sub.lift (fun v => .there (.there v)) : Sub Γ (.num :: .num :: Γ)).Matches E
        (ScopedEnv.cons j (ScopedEnv.cons i ρ)) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [distinct,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,not_not,
    apart_iff,alternatives,rowTerm_spec,LFPNumTerm.eval,(shift_matches M ρ _).evalN,
    (h _ _).evalN,(h _ _).evalS]
  constructor
  · intro g i j v hi hj hv hv'
    by_contra hn
    exact g i hi j hj hn v ((entry ..).mp hv).1 hv hv'
  exact fun g i hi j hj hn v _ hv hv' => hn (g i j v hi hj hv hv')

theorem widths_iff : (widths W P X A q).Realize E ρ ↔
    ∀ j, M.lt j p → M.le (Count.total M (F j) w) (num M q) := by
  simp only [widths,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,not_not,
    Count.term_spec,alternatives,rowTerm_spec,LFPNumTerm.eval,literal_spec,
    (shift_matches M ρ _).evalN,(shift_matches M ρ _).evalS]
  rfl

theorem menu_iff : (menu W P N A q).Realize E ρ ↔ Menu.valid M w (num M q) p n T := by
  rw [menu,OpenFormula.Realize,Matrix.someBelow_iff]
  simp only [not_exists,not_and]
  simp only [OpenFormula.Realize,not_not,
    widths_iff,distinct_iff,(shift_matches M ρ _).evalN,(shift_matches M ρ _).evalS]
  rfl

theorem served_iff : (served W P N X A Z).Realize E ρ ↔
    ∃ j, M.lt j p ∧ Polarity.realizes M w (num M 2) Y (Menu.rowAt M w p T (M.add x n) j) (F j) := by
  simp only [served,Matrix.someBelow_iff,Polarity.agrees_spec,literal_spec,alternatives,rowTerm_spec,
    LFPNumTerm.eval,(shift_matches M ρ _).evalN,(shift_matches M ρ _).evalS]
  rfl

theorem complete_iff : (complete W P N A Z).Realize E ρ ↔ PolarScore.solved M w (num M 2) p n T Y := by
  rw [complete,OpenFormula.Realize,Matrix.someBelow_iff]
  simp only [not_exists,not_and]
  simp only [OpenFormula.Realize,not_not,
    served_iff,(shift_matches M ρ _).evalN,(shift_matches M ρ _).evalS]
  rfl

end PolarScan


end FeasibleLowerBounds.Internal.Restriction
