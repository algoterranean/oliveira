module
public import FeasibleLowerBounds.Gain

/-! A term for the sum over requests of products of failure factors. Both loop bounds may be nonstandard. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Score
open Menu Digit Descent
abbrev Args := [Sort2.num,.num,.num,.num,.num,.num,.str,.str]
abbrev Row := Sort2.num :: Args
abbrev Cell := Sort2.num :: Row
def w0 : LFPNumTerm Args := .var .here
def r0 : LFPNumTerm Args := .var (.there .here)
def p0 : LFPNumTerm Args := .var (.there (.there .here))
def n0 : LFPNumTerm Args := .var (.there (.there (.there .here)))
def b0 : LFPNumTerm Args := .var (.there (.there (.there (.there .here))))
def v0 : LFPNumTerm Args := .var (.there (.there (.there (.there (.there .here)))))
def t0 : LFPStrTerm Args := .svar (.there (.there (.there (.there (.there (.there .here))))))
def y0 : LFPStrTerm Args := .svar (.there (.there (.there (.there (.there (.there (.there .here)))))))
def sh : Sub Args Cell := Sub.lift (fun v => .there (.there v))
def up : Sub Args Row := Sub.lift (fun v => .there v)

def cell (q : ℕ) : LFPNumTerm Cell :=
  let r := sh.natT r0
  let W := sh.natT w0
  let n := sh.natT n0
  let x := LFPNumTerm.var (Γ := Cell) (.there .here)
  let Q := powTerm r q
  let a := divTerm n Q x
  let e := remTerm n Q x
  let X := Link.rowTerm (sh.strT t0) W (.add (.mul a (sh.natT p0)) (.var .here))
  Gain.factorTerm W r q (sh.natT v0) (sh.strT y0) e X

def request (q : ℕ) : LFPNumTerm Row :=
  Product.term (cell q) (up.natT b0) (up.natT p0) (Sub.lift (fun i => i)).tuple

def params (W R p n b v : LFPNumTerm Γ) (T Y : LFPStrTerm Γ) : Sub Args Γ :=
  Sub.pushN W (Sub.pushN R (Sub.pushN p (Sub.pushN n (Sub.pushN b (Sub.pushN v
    (Sub.pushS T (Sub.pushS Y Sub.empty)))))))

def term (q : ℕ) (W R p n b v : LFPNumTerm Γ) (T Y : LFPStrTerm Γ) :=
  Partial.term (request q) b (.mul n (powTerm R q)) (params W R p n b v T Y).tuple

variable (M : VPVModel.{u}) (w r p n b : M.Num) (q : ℕ) (T : M.Str) (v : M.Num) (Y : M.Str)
def data : Context M Args :=
  ScopedEnv.cons w (ScopedEnv.cons r (ScopedEnv.cons p (ScopedEnv.cons n
    (ScopedEnv.cons b (ScopedEnv.cons v (ScopedEnv.cons T (Count.on M Y)))))))

def rowData (x : M.Num) : Context M Row := ScopedEnv.cons x (data M w r p n b T v Y)
def score := Partial.sum M (request q) (data M w r p n b T v Y) b (slots M r n q)

local notation "E" => M.toLFPInterp

theorem term_spec (W R P N B V : LFPNumTerm Γ) (A Z : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term q W R P N B V A Z).eval E ρ =
      score M (W.eval E ρ) (R.eval E ρ) (P.eval E ρ) (N.eval E ρ) (B.eval E ρ) q (A.eval E ρ)
        (V.eval E ρ) (Z.eval E ρ) := by
  have h := ((((((((Sub.empty_match M ρ).pushS Z).pushS A).pushN V).pushN B).pushN N).pushN P).pushN R).pushN W
  rw [term,Partial.term_spec,params,h.tuple,LFPNumTerm.eval,powTerm_spec]
  rfl

theorem cell_spec (x j : M.Num) :
    Partial.val M (cell q) (rowData M w r p n b T v Y x) j =
      Gain.factor M w r q v Y (word M r n q x) (alternative M w r p n q T x j) := by
  simp only [Partial.val,cell,Gain.factor_spec,rem_spec,Link.rowTerm_spec,
    div_spec,powTerm_spec,LFPNumTerm.eval]
  rfl

theorem request_spec (x : M.Num) :
    Partial.val M (request q) (data M w r p n b T v Y) x =
      Product.value M (cell q) (rowData M w r p n b T v Y x) b p := by
  have h : (Sub.lift (fun v => v)).Matches E (rowData M w r p n b T v Y x)
      (rowData M w r p n b T v Y x) := ⟨fun _ => rfl,fun _ => rfl⟩
  rw [Partial.val,request,Product.term_spec]
  exact congrArg (fun d => Product.value M (cell q) d b p) h.tuple


local notation "Q" => pow M r q
local notation "m" => slots M r n q

variable (hr : M.le M.one r) (he : r = Small.num M q)
  (hf : Product.Fits M b (Descent.pow M r q) p) (ht : Menu.valid M w r p n T)
include hf

theorem request_le (x : M.Num) :
    M.le (Partial.val M (request q) (data M w r p n b T v Y) x) b := by
  rw [request_spec]
  exact Product.bounded M _ _ _ hf.start _

theorem final (hs : M.lt (score M w r p n b q T w Y) (Product.power M b Q p)) :
    solved M w r p n q T Y := by
  apply solve
  intro x hx
  by_contra! h
  have hl := Partial.term_le M (request q) (data M w r p n b T w Y) b m
    (request_le M w r p n b q T w Y hf) hx
  rw [request_spec] at hl
  have ha := leLt M hl hs
  apply ha.2
  apply hf.constant
  intro j hj
  rw [cell_spec]
  exact Gain.failure _ _ _ _ _ _ _ (h j hj)

include hr he ht

theorem initial :
    M.le (score M w r p n b q T M.zero Y)
      (M.mul (Product.power M b (Gap.gap M Q M.one) p) m) := by
  apply Partial.upper M _ _ _ _ _ (request_le M w r p n b q T M.zero Y hf)
  intro x hx
  rw [request_spec]
  have hsub : M.le (Gap.gap M Q M.one) Q := Count.bounded M _ _
  apply (hf.smaller hsub).dominates _ _ _ p (reflN M p)
  intro j hj
  rw [cell_spec]
  have h₀ := (ht _ (Digit.split M n Q x hx).1).1 j hj
  exact Gain.initial _ _ _ _ _ _ _ hr h₀ he

theorem average (hv : M.lt v w) :
    Colors.sum M (fun c => score M w r p n b q T (M.add v M.one) (Palette.write M r v Y c)) q =
      M.mul (Small.num M q) (score M w r p n b q T v Y) := by
  let v' := M.add v M.one
  let Z := Palette.write M r v Y
  let η := fun c => data M w r p n b T v' (Z c)
  apply Partial.average M q (request q) _ η _ _ (request_le M w r p n b q T v Y hf)
    (fun c _ => request_le M w r p n b q T v' (Z c) hf)
  intro x hx
  obtain ⟨ha,hw,_⟩ := Digit.split M n Q x hx
  have hg := ht _ ha
  let H := fun j => M.bit (alternative M w r p n q T x j) v
  let θ := fun c => rowData M w r p n b T v' (Z c) x
  simp only [η,request_spec]
  apply hf.average q (cell q) _ θ H
  · intro i _
    rw [cell_spec]; exact Gain.factor_le _ _ _ _ _ _ _ _ hr
  · intro c _ i _
    rw [show θ c = rowData M w r p n b T v' (Z c) x from rfl,cell_spec]
    exact Gain.factor_le _ _ _ _ _ _ _ _ hr
  · exact fun i j hi hj => hg.2 i j v hi hj
  · intro i _ h c hc
    rw [show θ c = rowData M w r p n b T v' (Z c) x from rfl,cell_spec,cell_spec]
    exact Gain.factor_miss _ _ _ _ _ _ _ _ (by rw [he]; exact hc) h
  · intro i hi
    simp only [θ,cell_spec]
    have ha := Gain.factor_average M w r q v Y (word M r n q x)
      (alternative M w r p n q T x i) hr (hg.1 _ hi) he hv hw
    rw [← he]
    exact ha

theorem choose (hv : M.lt v w) :
    ∃ c, M.lt c r ∧ M.le (score M w r p n b q T (M.add v M.one) (Palette.write M r v Y c))
      (score M w r p n b q T v Y) := by
  have h := ltLe M (Signal.zero_lt M) hr
  obtain ⟨c,hc,hc'⟩ := Colors.choose M _ q _ (by rw [← he]; exact h)
    (average M w r p n b q T v Y hr he hf ht hv)
  exact ⟨c,by rw [he]; exact hc,hc'⟩

end Score

end Internal
end FeasibleLowerBounds
