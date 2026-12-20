module
public import FeasibleLowerBounds.InternalScore

/-! The simultaneous coloring algorithm. At each vertex take the first color for which the score does not increase. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace ColorScan
abbrev Args := [Sort2.num,.num,.num,.num,.num,.str]
abbrev Stage := Sort2.num :: .str :: Args
abbrev Trial := Sort2.num :: Stage
def v0 : LFPNumTerm Stage := .var .here
def y0 : LFPStrTerm Stage := .svar (.there .here)
def w0 : LFPNumTerm Stage := .var (.there (.there .here))
def r0 : LFPNumTerm Stage := .var (.there (.there (.there .here)))
def p0 : LFPNumTerm Stage := .var (.there (.there (.there (.there .here))))
def n0 : LFPNumTerm Stage := .var (.there (.there (.there (.there (.there .here)))))
def b0 : LFPNumTerm Stage := .var (.there (.there (.there (.there (.there (.there .here))))))
def t0 : LFPStrTerm Stage := .svar (.there (.there (.there (.there (.there (.there (.there .here)))))))
def sh : Sub Stage Trial := Sub.lift (fun i => .there i)
def top : L2NumTerm Stage := .var (.there (.there (.there .here)))

def trial (q : ℕ) : OpenFormula Trial :=
  let r := sh.natT r0
  let v := sh.natT v0
  let y := sh.strT y0
  let f := Score.term q (sh.natT w0) r (sh.natT p0) (sh.natT n0) (sh.natT b0)
  .leNum (f (.add v .one) (sh.strT t0) (Palette.writeTerm r v y (.var .here)))
    (f v (sh.strT t0) y)

def color (q : ℕ) := LFPNumTerm.minNum top (trial q) (Sub.lift (fun v => v)).tuple

def loop (q : ℕ) : Loop Args where
  init := Partial.ones .zero
  step := Palette.writeTerm r0 v0 y0 (color q)
  cap := .mul (.add (.var .here) .one) (.var (.there (.there .here)))

def params (W R p n b : LFPNumTerm Γ) (T : LFPStrTerm Γ) : Sub Args Γ :=
  Sub.pushN W (Sub.pushN R (Sub.pushN p (Sub.pushN n (Sub.pushN b (Sub.pushS T Sub.empty)))))

def term (q : ℕ) (W R p n b : LFPNumTerm Γ) (T : LFPStrTerm Γ) :=
  (loop q).state W (params W R p n b T)

def full : OpenFormula Stage :=
  .not (Matrix.someBelow v0 (.not (.leNum
    (.add (Palette.colorTerm (sh.natT r0) (sh.strT y0) (.var .here)) .one) (sh.natT r0))))

def ok (q : ℕ) : OpenFormula Stage :=
  let s := Score.term q w0 r0 p0 n0 b0 v0 t0 y0
  .and full (.leNum (.add s .one) (Product.powerTerm b0 (Descent.powTerm r0 q) p0))

variable (M : VPVModel.{u}) (w r p n b : M.Num) (q : ℕ) (T : M.Str)
def data : Context M Args :=
  ScopedEnv.cons w (ScopedEnv.cons r (ScopedEnv.cons p (ScopedEnv.cons n
    (ScopedEnv.cons b (Count.on M T)))))

def run := (loop q).value M (data M w r p n b T) w

local notation "E" => M.toLFPInterp
theorem term_spec (W R P N B : LFPNumTerm Γ) (A : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term q W R P N B A).eval E ρ = run M (W.eval E ρ) (R.eval E ρ) (P.eval E ρ)
      (N.eval E ρ) (B.eval E ρ) q (A.eval E ρ) := by
  have h := ((((((Sub.empty_match M ρ).pushS A).pushN B).pushN N).pushN P).pushN R).pushN W
  rw [term,Loop.state,LFPStrTerm.eval,params,h.tuple]
  rfl

variable (v : M.Num) (Y : M.Str)

def stage : Context M Stage := ScopedEnv.cons v (ScopedEnv.cons Y (data M w r p n b T))
def pick := M.minNumVal top (trial q) (stage M w r p n b T v Y)

local notation "S" => Score.score M w r p n b q T
local notation "D" => data M w r p n b T
local notation "η" => stage M w r p n b T v Y
local notation "Q" => Descent.pow M r q

def valid := Palette.total M v r Y ∧ M.lt (S v Y) (Product.power M b Q p)

theorem trial_iff (c : M.Num) :
    (trial q).Realize E (ScopedEnv.cons c η) ↔
      M.le (S (M.add v M.one) (Palette.write M r v Y c)) (S v Y) := by
  rw [trial,OpenFormula.Realize,Score.term_spec,Score.term_spec,Palette.write_spec]
  rfl

theorem update :
    (loop q).update M D v Y = Palette.write M r v Y (pick M w r p n b q T v Y) := by
  have h : (Sub.lift (fun v => v)).Matches E η η := ⟨fun _ => rfl,fun _ => rfl⟩
  change (Palette.writeTerm r0 v0 y0 (color q)).eval E η = _
  rw [Palette.write_spec,color,LFPNumTerm.eval,h.tuple]
  rfl

theorem full_iff : full.Realize E η ↔ Palette.total M v r Y := by
  rw [full,OpenFormula.Realize,Matrix.someBelow_iff]
  simp only [not_exists,not_and,OpenFormula.Realize,not_not]
  exact forall_congr' fun i => imp_congr Iff.rfl (succ_le M)

theorem valid_iff : Loop.holds M (Reduce.asBounded (ok q)) D v Y ↔ valid M w r p n b q T v Y := by
  apply (Branch.flag_iff M (ok q) η).trans
  rw [ok,OpenFormula.Realize,full_iff,OpenFormula.Realize,Product.power_spec,
    Descent.powTerm_spec,LFPNumTerm.eval,Score.term_spec]
  exact and_congr Iff.rfl (succ_le M)


def budget :=
  M.lt (M.mul (Product.power M b (Gap.gap M Q M.one) p) (Menu.slots M r n q))
    (Product.power M b Q p)

variable (hr : M.le M.one r) (he : r = Small.num M q)
  (hf : Product.Fits M b (Descent.pow M r q) p) (ht : Menu.valid M w r p n T)
include hr he hf ht

theorem picked (hv : M.lt v w) :
    let c := pick M w r p n b q T v Y
    M.lt c r ∧ M.le (S (M.add v M.one) (Palette.write M r v Y c)) (S v Y) := by
  obtain ⟨i,hi,hs⟩ := Score.choose M w r p n b q T v Y hr he hf ht hv
  have h := trial_iff M w r p n b q T v Y
  obtain ⟨hc,hg⟩ := Digit.found M top (trial q) η (i := i) hi ((h i).mpr hs)
  exact ⟨hc,(h _).mp hg⟩

theorem invariant (hb : budget M r p n b q) :
    valid M w r p n b q T w (run M w r p n b q T) := by
  apply (valid_iff M w r p n b q T w _).mp
  apply (loop q).verify M (Reduce.asBounded (ok q)) D w
  · apply (valid_iff M w r p n b q T _ _).mpr
    exact ⟨fun i hi => (ltZero M i hi).elim,
      leLt M (Score.initial M w r p n b q T _ hr he hf ht) hb⟩
  intro i hi Z ih
  have h := (valid_iff M w r p n b q T i Z).mp ih
  obtain ⟨hc,hs⟩ := picked M w r p n b q T i Z hr he hf ht hi
  rw [update]
  refine ⟨Append.length _ _ _ _ _,(valid_iff M w r p n b q T _ _).mpr ?_⟩
  exact ⟨Palette.total_write M r i Z _ h.1 hc,leLt M hs h.2⟩

theorem simultaneous (hb : budget M r p n b q) :
    let Z := run M w r p n b q T
    Palette.total M w r Z ∧ Menu.solved M w r p n q T Z := by
  have h := invariant M w r p n b q T hr he hf ht hb
  exact ⟨h.1,Score.final M w r p n b q T _ hf h.2⟩

end ColorScan

end Internal
end FeasibleLowerBounds
