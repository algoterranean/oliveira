module
public import FeasibleLowerBounds.SignedGain

/-! The first n groups of p rows give supports. The next n groups give their individual signs. Within each group the supports are disjoint. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace PolarScore
open Menu Digit Descent
open _root_.FeasibleLowerBounds.Internal.Score (Args Row Cell w0 r0 p0 n0 b0 v0 t0 y0 sh up params data rowData)

def solved (w r p n : M.Num) (T Y : M.Str) :=
  ∀ x, M.lt x n → ∃ j, M.lt j p ∧ Polarity.realizes M w r Y
    (rowAt M w p T (M.add x n) j) (rowAt M w p T x j)

def cell (q : ℕ) : LFPNumTerm Cell :=
  let r := sh.natT r0
  let W := sh.natT w0
  let n := sh.natT n0
  let x := LFPNumTerm.var (Γ := Cell) (.there .here)
  let H := Link.rowTerm (sh.strT t0) W (.add (.mul (.add x n) (sh.natT p0)) (.var .here))
  let X := Link.rowTerm (sh.strT t0) W (.add (.mul x (sh.natT p0)) (.var .here))
  PolarGain.factorTerm W r q (sh.natT v0) (sh.strT y0) H X

def request (q : ℕ) : LFPNumTerm Row :=
  Product.term (cell q) (up.natT b0) (up.natT p0) (Sub.lift (fun i => i)).tuple

def term (q : ℕ) (W R p n b v : LFPNumTerm Γ) (T Y : LFPStrTerm Γ) :=
  Partial.term (request q) b n (params W R p n b v T Y).tuple

variable (w r p n b : M.Num) (q : ℕ) (T : M.Str) (v : M.Num) (Y : M.Str)
def score := Partial.sum M (request q) (data M w r p n b T v Y) b n

local notation "E" => M.toLFPInterp

theorem term_spec (W R P N B V : LFPNumTerm Γ) (A Z : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term q W R P N B V A Z).eval E ρ =
      score M (W.eval E ρ) (R.eval E ρ) (P.eval E ρ) (N.eval E ρ) (B.eval E ρ) q (A.eval E ρ)
        (V.eval E ρ) (Z.eval E ρ) := by
  have h := ((((((((Sub.empty_match M ρ).pushS Z).pushS A).pushN V).pushN B).pushN N).pushN P).pushN R).pushN W
  rw [term,Partial.term_spec,Score.params,h.tuple]
  rfl

theorem cell_spec (x j : M.Num) :
    Partial.val M (cell q) (rowData M w r p n b T v Y x) j =
      PolarGain.factor M w r q v Y (rowAt M w p T (M.add x n) j) (rowAt M w p T x j) := by
  simp only [Partial.val,cell,PolarGain.factor_spec,Link.rowTerm_spec,LFPNumTerm.eval]
  rfl

theorem request_spec (x : M.Num) :
    Partial.val M (request q) (data M w r p n b T v Y) x =
      Product.value M (cell q) (rowData M w r p n b T v Y x) b p := by
  have h : (Sub.lift (fun v => v)).Matches E (rowData M w r p n b T v Y x)
      (rowData M w r p n b T v Y x) := ⟨fun _ => rfl,fun _ => rfl⟩
  rw [Partial.val,request,Product.term_spec]
  exact congrArg (fun d => Product.value M (cell q) d b p) h.tuple

local notation "Q" => pow M r q

variable (hr : M.le M.one r) (he : r = Small.num M 2)
  (hf : Product.Fits M b (Descent.pow M r q) p) (ht : Menu.valid M w (num M q) p n T)
include hf

theorem request_le (x : M.Num) :
    M.le (Partial.val M (request q) (data M w r p n b T v Y) x) b := by
  rw [request_spec]
  exact Product.bounded M _ _ _ hf.start _

theorem final (hs : M.lt (score M w r p n b q T w Y) (Product.power M b Q p)) :
    solved M w r p n T Y := by
  intro x hx
  by_contra! h
  have hl := Partial.term_le M (request q) (data M w r p n b T w Y) b n
    (request_le M w r p n b q T w Y hf) hx
  rw [request_spec] at hl
  have ha := leLt M hl hs
  apply ha.2
  apply hf.constant
  intro j hj
  rw [cell_spec]
  exact PolarGain.failure _ _ _ _ _ _ _ (h j hj)

include hr ht

theorem initial :
    M.le (score M w r p n b q T M.zero Y)
      (M.mul (Product.power M b (Gap.gap M Q M.one) p) n) := by
  apply Partial.upper M _ _ _ _ _ (request_le M w r p n b q T M.zero Y hf)
  intro x hx
  rw [request_spec]
  have hsub : M.le (Gap.gap M Q M.one) Q := Count.bounded M _ _
  apply (hf.smaller hsub).dominates _ _ _ p (reflN M p)
  intro j hj
  rw [cell_spec]
  have h₀ := (ht _ hx).1 j hj
  exact PolarGain.initial _ _ _ _ _ _ _ hr h₀

include he
theorem average (hv : M.lt v w) :
    Colors.sum M (fun c => score M w r p n b q T (M.add v M.one) (Palette.write M r v Y c)) 2 =
      M.mul (Small.num M 2) (score M w r p n b q T v Y) := by
  let v' := M.add v M.one
  let Z := Palette.write M r v Y
  let η := fun c => data M w r p n b T v' (Z c)
  apply Partial.average M 2 (request q) _ η _ _ (request_le M w r p n b q T v Y hf)
    (fun c _ => request_le M w r p n b q T v' (Z c) hf)
  intro x hx
  have hg := ht x hx
  let H := fun j => M.bit (rowAt M w p T x j) v
  let θ := fun c => rowData M w r p n b T v' (Z c) x
  simp only [η,request_spec]
  apply hf.average 2 (cell q) _ θ H
  · intro i _
    rw [cell_spec]; exact PolarGain.factor_le _ _ _ _ _ _ _ _ hr
  · intro c _ i _
    rw [show θ c = rowData M w r p n b T v' (Z c) x from rfl,cell_spec]
    exact PolarGain.factor_le _ _ _ _ _ _ _ _ hr
  · exact fun i j hi hj => hg.2 i j v hi hj
  · intro i _ h c hc
    rw [show θ c = rowData M w r p n b T v' (Z c) x from rfl,cell_spec,cell_spec]
    exact PolarGain.factor_miss _ _ _ _ _ _ _ _ (by rw [he]; exact hc) h
  · intro i hi
    simp only [θ,cell_spec]
    have ha := PolarGain.factor_average M w r q v Y (rowAt M w p T (M.add x n) i)
      (rowAt M w p T x i) hr (hg.1 _ hi) he hv
    rw [← he]
    exact ha

theorem choose (hv : M.lt v w) :
    ∃ c, M.lt c r ∧ M.le (score M w r p n b q T (M.add v M.one) (Palette.write M r v Y c))
      (score M w r p n b q T v Y) := by
  have h := ltLe M (Signal.zero_lt M) hr
  obtain ⟨c,hc,hc'⟩ := Colors.choose M _ 2 _ (by rw [← he]; exact h)
    (average M w r p n b q T v Y hr he hf ht hv)
  exact ⟨c,by rw [he]; exact hc,hc'⟩

end PolarScore


end FeasibleLowerBounds.Internal.Restriction
