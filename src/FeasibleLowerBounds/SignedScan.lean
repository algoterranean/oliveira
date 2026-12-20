module
public import FeasibleLowerBounds.SignedScore

/-! Scan each coordinate once, choosing a binary extension with nonincreasing score. Exact products fit the fixed polynomial cap. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace PolarScan
open _root_.FeasibleLowerBounds.Internal.ColorScan (Args Stage Trial v0 y0 w0 r0 p0 n0 b0 t0 sh top params full data stage)

def trial (q : ℕ) : OpenFormula Trial :=
  let r := sh.natT r0
  let v := sh.natT v0
  let y := sh.strT y0
  let f := PolarScore.term q (sh.natT w0) r (sh.natT p0) (sh.natT n0) (sh.natT b0)
  .leNum (f (.add v .one) (sh.strT t0) (Palette.writeTerm r v y (.var .here)))
    (f v (sh.strT t0) y)

def color (q : ℕ) := LFPNumTerm.minNum top (trial q) (Sub.lift (fun v => v)).tuple

def loop (q : ℕ) : Loop ColorScan.Args where
  init := Partial.ones .zero
  step := Palette.writeTerm r0 v0 y0 (color q)
  cap := .mul (.add (.var .here) .one) (.var (.there (.there .here)))

def term (q : ℕ) (W R p n b : LFPNumTerm Γ) (T : LFPStrTerm Γ) :=
  (loop q).state W (ColorScan.params W R p n b T)

def ok (q : ℕ) : OpenFormula Stage :=
  let s := PolarScore.term q w0 r0 p0 n0 b0 v0 t0 y0
  .and full (.leNum (.add s .one) (Product.powerTerm b0 (Descent.powTerm r0 q) p0))

variable (w r p n b : M.Num) (q : ℕ) (T : M.Str)
def run := (loop q).value M (ColorScan.data M w r p n b T) w

local notation "E" => M.toLFPInterp
theorem term_spec (W R P N B : LFPNumTerm Γ) (A : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term q W R P N B A).eval E ρ = run M (W.eval E ρ) (R.eval E ρ) (P.eval E ρ)
      (N.eval E ρ) (B.eval E ρ) q (A.eval E ρ) := by
  have h := ((((((Sub.empty_match M ρ).pushS A).pushN B).pushN N).pushN P).pushN R).pushN W
  rw [term,Loop.state,LFPStrTerm.eval,ColorScan.params,h.tuple]
  rfl

variable (v : M.Num) (Y : M.Str)

def pick := M.minNumVal top (trial q) (stage M w r p n b T v Y)

local notation "S" => PolarScore.score M w r p n b q T
local notation "D" => ColorScan.data M w r p n b T
local notation "η" => stage M w r p n b T v Y
local notation "Q" => Descent.pow M r q

def valid := Palette.total M v r Y ∧ M.lt (S v Y) (Product.power M b Q p)

theorem trial_iff (c : M.Num) :
    (trial q).Realize E (ScopedEnv.cons c η) ↔
      M.le (S (M.add v M.one) (Palette.write M r v Y c)) (S v Y) := by
  rw [trial,OpenFormula.Realize,PolarScore.term_spec,PolarScore.term_spec,Palette.write_spec]
  rfl

theorem update :
    (loop q).update M D v Y = Palette.write M r v Y (pick M w r p n b q T v Y) := by
  have h : (Sub.lift (fun v => v)).Matches E η η := ⟨fun _ => rfl,fun _ => rfl⟩
  change (Palette.writeTerm r0 v0 y0 (color q)).eval E η = _
  rw [Palette.write_spec,color,LFPNumTerm.eval,h.tuple]
  rfl

theorem valid_iff : Loop.holds M (Reduce.asBounded (ok q)) D v Y ↔ valid M w r p n b q T v Y := by
  apply (Branch.flag_iff M (ok q) η).trans
  rw [ok,OpenFormula.Realize,ColorScan.full_iff,OpenFormula.Realize,Product.power_spec,
    Descent.powTerm_spec,LFPNumTerm.eval,PolarScore.term_spec]
  exact and_congr Iff.rfl (succ_le M)


def budget :=
  M.lt (M.mul (Product.power M b (Gap.gap M Q M.one) p) n)
    (Product.power M b Q p)

variable (hr : M.le M.one r) (he : r = Small.num M 2)
  (hf : Product.Fits M b (Descent.pow M r q) p) (ht : Menu.valid M w (num M q) p n T)
section
include hr he hf ht

theorem picked (hv : M.lt v w) :
    let c := pick M w r p n b q T v Y
    M.lt c r ∧ M.le (S (M.add v M.one) (Palette.write M r v Y c)) (S v Y) := by
  obtain ⟨i,hi,hs⟩ := PolarScore.choose M w r p n b q T v Y hr he hf ht hv
  have h := trial_iff M w r p n b q T v Y
  obtain ⟨hc,hg⟩ := Digit.found M top (trial q) η (i := i) hi ((h i).mpr hs)
  exact ⟨hc,(h _).mp hg⟩

theorem invariant (hb : budget M r p n b q) :
    valid M w r p n b q T w (run M w r p n b q T) := by
  apply (valid_iff M w r p n b q T w _).mp
  apply (loop q).verify M (Reduce.asBounded (ok q)) D w
  · apply (valid_iff M w r p n b q T _ _).mpr
    exact ⟨fun i hi => (ltZero M i hi).elim,
      leLt M (PolarScore.initial M w r p n b q T _ hr hf ht) hb⟩
  intro i hi Z ih
  have h := (valid_iff M w r p n b q T i Z).mp ih
  obtain ⟨hc,hs⟩ := picked M w r p n b q T i Z hr he hf ht hi
  rw [update]
  refine ⟨Append.length _ _ _ _ _,(valid_iff M w r p n b q T _ _).mpr ?_⟩
  exact ⟨Palette.total_write M r i Z _ h.1 hc,leLt M hs h.2⟩

theorem simultaneous (hb : budget M r p n b q) :
    let Z := run M w r p n b q T
    Palette.total M w r Z ∧ PolarScore.solved M w r p n T Z := by
  have h := invariant M w r p n b q T hr he hf ht hb
  exact ⟨h.1,PolarScore.final M w r p n b q T _ hf h.2⟩


end

theorem binary {t : ℕ} (hq : 1 ≤ q) (ht' : 0 < t) (hw : M.le M.one w)
    (hn : M.le n (pow M w t)) (hT : Menu.valid M w (num M q) (Binary.count M w (2^q) t) n T) :
    let a := num M 2
    let k := Binary.count M w (2^q) t
    let Z := run M w a k n (Binary.space M w (2^q) t) q T
    Palette.total M w a Z ∧ PolarScore.solved M w a k n T Z := by
  have h : 2 ≤ 2^q := by simpa using (Nat.pow_le_pow_right (n := 2) (by decide) hq)
  have hfit := Binary.exact_products M w t (a := 2^q) (by omega) hw
  have hstrict := Binary.strict M w t h hw ht' hn
  rw [numPower] at hfit hstrict
  exact simultaneous M w _ _ n _ q T (numPos M (by decide)) rfl hfit hT hstrict

end PolarScan


end FeasibleLowerBounds.Internal.Restriction
