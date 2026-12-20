module
public import FeasibleLowerBounds.Signal

/-! Open graph tests on permanent registers and a circuit-wide induction comparing the two scans. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Observe
open Link

def checkRow (φ : Test) (w : LFPNumTerm Γ) (S G : LFPStrTerm Γ) :=
  (Sub.pushS S (Sub.pushN w (Sub.pushS G Sub.empty))).propT φ

def viewTerm (φ : Test) (w C : LFPNumTerm Γ) (S G : LFPStrTerm Γ) :=
  let b := LFPNumTerm.mul C w
  let h := Register.readTerm b C S
  let T := Register.getTerm b S
  let sh : Sub Γ (.num :: Γ) := Sub.lift (fun i => .there i)
  let W := sh.natT w
  Matrix.someBelow h (checkRow φ W (rowTerm (sh.strT T) W (.var .here)) (sh.strT G))

variable (M : VPVModel.{u}) {φ : Test} {A : M.Str → Prop}
theorem checkRow_spec (w : LFPNumTerm Γ) (S G : LFPStrTerm Γ) (ρ : Context M Γ)
    (ha : represents M (w.eval M.toLFPInterp ρ) (G.eval M.toLFPInterp ρ) φ A) :
    (checkRow φ w S G).Realize M.toLFPInterp ρ ↔ A (S.eval M.toLFPInterp ρ) :=
  ((((Sub.empty_match M ρ).pushS G).pushN w).pushS S).realize φ |>.trans (ha _)

theorem view_spec (w C : LFPNumTerm Γ) (S G : LFPStrTerm Γ) (ρ : Context M Γ)
    (ha : represents M (w.eval M.toLFPInterp ρ) (G.eval M.toLFPInterp ρ) φ A) :
    (viewTerm φ w C S G).Realize M.toLFPInterp ρ ↔
    view M (w.eval M.toLFPInterp ρ) (C.eval M.toLFPInterp ρ) A (S.eval M.toLFPInterp ρ) := by
  rw [viewTerm,Matrix.someBelow_iff]
  apply exists_congr
  intro i
  have he : (Sub.lift (fun v => .there v) : Sub Γ (.num :: Γ)).Matches M.toLFPInterp
      (ScopedEnv.cons i ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  apply and_congr Iff.rfl
  rw [checkRow_spec M _ _ _ _ (A := A) (by rw [he.evalN,he.evalS]; exact ha),
    rowTerm_spec,he.evalN,he.evalS]
  rfl

end Observe

namespace Compare
open Observe Link

def arrow (fwd : Bool) (p q : Prop) := if fwd then (p → q) else (q → p)
def test (fwd : Bool) (p q : OpenFormula Γ) := if fwd then p.imp q else q.imp p

variable (M : VPVModel.{u}) (w C : M.Num)
def relate (d : Bool) (A : M.Str → Prop) (S T : M.Str) := arrow d (Signal.on M S) (view M w C A T)

theorem open_relation (d : Bool) {A : M.Str → Prop} {φ : Observe.Test} (G : M.Str)
    (ha : represents M w G φ A) (U T : M.Str) :
    Definable M (fun i => relate M w C d A (row M U M.one i) (row M T (Reduce.cap M w C) i)) := by
  let Γ := [Sort2.num,.num,.num,.str,.str,.str]
  let i := LFPNumTerm.var (Γ := Γ) .here
  let W := LFPNumTerm.var (Γ := Γ) (.there .here)
  let B := LFPNumTerm.var (Γ := Γ) (.there (.there .here))
  let X := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there .here)))
  let Y := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there (.there .here))))
  let Z := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there (.there (.there .here)))))
  let p := OpenFormula.bit (rowTerm X .one i) .zero
  let R := rowTerm Y (GateScan.stride W B) i
  let ρ : Context M [.num,.num,.str,.str,.str] :=
    ScopedEnv.cons w (ScopedEnv.cons C (ScopedEnv.cons U (ScopedEnv.cons T (Count.on M G))))
  refine ⟨_,ρ,test d p (viewTerm φ W B R Z),fun j => ?_⟩
  have he := view_spec M W B R Z (ScopedEnv.cons j ρ) (A := A) (φ := φ) ha
  cases d
  · exact imp_congr he Iff.rfl
  exact imp_congr Iff.rfl he


variable (D : Net M) (X Y U T : M.Str) (d : Bool) (A : M.Str → Prop)
local notation "V" => Reduce.cap M w C
local notation "Rel" => relate M w C d A

def inputs :=
  (∀ i, M.le i D.H → Rel (row M X M.one i) (row M U V i)) ∧
  (∀ i, M.lt i D.H → Rel (row M Y M.one i) (row M T V i))

theorem transfer {φ : Observe.Test} (G : M.Str) (ha : represents M w G φ A)
    (hs : inputs M w C D X Y U T d A) (S F : M.Str)
    (step : ∀ i, M.lt i D.H →
      Rel (D.lhs M.one X S i) (D.lhs V U F i) →
      Rel (D.rhs M.one Y S i) (D.rhs V T F i) →
      Rel (row M S M.one i) (row M F V i)) :
    Rel (D.out M.one X S) (D.out V U F) := by
  have h := strong M (open_relation M w C d G ha S F) D.H (by
    intro i hi ih
    exact step i hi
      (Wire.relate M D.H M.one D.L X S i V U F Rel ih (hs.1 i hi.1))
      (Wire.relate M D.H M.one D.R Y S i V T F Rel ih (hs.2 i hi)))
  exact Wire.relate M D.H M.one D.L X S D.H V U F Rel h (hs.1 _ (reflN _ _))

end Compare

namespace GateScan
open Observe Simulation
variable (M : VPVModel.{u}) (w C r P : M.Num) (q : ℕ) (D : Net M) (X Y : M.Str)
local notation "A" => lhs M w C r P q D X Y
local notation "B" => rhs M w C r P q D X Y
local notation "Z" => gate M w C r P q D X Y
local notation "Out" => out M w C r P q D X Y

variable (hp : Bank.Params M C r P q) (hs : sources M w C r P q D X Y)
include hp hs

theorem forward (K U T : M.Str)
    (ha : Compare.inputs M w C D U T X Y true (included M w K))
    (hk : safe M w C r P q D X Y K) :
    Signal.accept M D U T → view M w C (included M w K) Out := by
  apply Compare.transfer M w C D U T X Y true (included M w K) K (subset_spec _ _ _) ha
    (Signal.run M D U T) (run M w C r P q D X Y)
  intro i hi hx hy
  change Signal.gate M D U T i → view M w C (included M w K) (Z i)
  rw [equation M w C r P q D X Y hp hs hi,Signal.equation M D U T hi]
  obtain ⟨hl,hr⟩ := records M w C r P q D X Y hp hs hi
  intro h
  exact Combine.positive M w C r P q (D.op i) (A i) (B i) hp hl hr K (hk _ hi)
    (Signal.monotone _ hx hy h)

theorem backward (G U T : M.Str)
    (ha : Compare.inputs M w C D U T X Y false (clique M w G))
    (hg : requests M w C r P q D X Y G) :
    view M w C (clique M w G) Out → Signal.accept M D U T := by
  apply Compare.transfer M w C D U T X Y false (clique M w G) G (graph_spec _ _ _) ha
    (Signal.run M D U T) (run M w C r P q D X Y)
  intro i hi hx hy
  change view M w C (clique M w G) (Z i) → Signal.gate M D U T i
  rw [equation M w C r P q D X Y hp hs hi,Signal.equation M D U T hi]
  obtain ⟨hl,hr⟩ := records M w C r P q D X Y hp hs hi
  intro h
  exact Signal.monotone _ hx hy
    (Combine.negative M w C r P q (D.op i) (A i) (B i) hp hl hr G (hg _ hi) h)

end GateScan


end Internal
end FeasibleLowerBounds
