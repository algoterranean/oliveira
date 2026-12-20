module
public import FeasibleLowerBounds.SignedRequest

/-! Pack a bounded sequence of request terms into the support matrix and the two halves of the simultaneous-choice input. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Batch
open Weighted.Data (shift shift_matches id_matches)
open Link Digit
variable (J : Request (.num :: Γ)) (W N P : LFPNumTerm Γ) (R : LFPStrTerm Γ)

def footprints := Tabulate.term (J.support (shift.natT W)) W N

def slotAt (a : LFPNumTerm (.num :: Γ)) : Sub (.num :: Γ) (.num :: Γ) :=
  Sub.pushN a shift

def fetch : LFPStrTerm (.num :: Γ) :=
  let n := shift.natT N
  let m := LFPNumTerm.add n n
  let p := shift.natT P
  let x := divTerm m p (.var .here)
  let j := remTerm m p (.var .here)
  let get := fun a => (J.subst (slotAt a)).option (shift.natT W) (shift.strT R) j
  Branch.cond (.leNum n x) (get (Gap.term x n) true) (get x false)

def menu := Tabulate.term (fetch J W N P R) W (.mul (.add N N) P)

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ
local notation "n" => N.eval E ρ
local notation "p" => P.eval E ρ
local notation "X" => R.eval E ρ
local notation "U" => LFPStrTerm.eval E (footprints J W N) ρ
local notation "T" => LFPStrTerm.eval E (menu J W N P R) ρ
local notation "s" => fun i => J.read M (ScopedEnv.cons i ρ)

theorem footprint_row {i : M.Num} (hi : M.lt i n) :
    row M U w i = (s i).support w := by
  have h := J.support_spec M (ScopedEnv.cons i ρ) (shift.natT W)
  rw [(shift_matches M ρ i).evalN] at h
  rw [footprints,Tabulate.term_spec]
  refine (Tabulate.atRow _ M _ _ _ hi ?_).trans h
  rw [h]
  exact Slot.short ..

theorem bounded {r k : M.Num} (h : ∀ i, M.lt i n → (s i).valid w r k) :
    Sparse.GoodTable M w n (M.mul r k) U := by
  intro i hi
  rw [Link.width,footprint_row M J W N ρ hi]
  exact Slot.bound _ _ _ _ (h i hi)

open scoped Classical
theorem fetch_spec (x j : M.Num) (hx : M.lt x (M.add n n)) (hj : M.lt j p) :
    (fetch J W N P R).eval E (ScopedEnv.cons (coord M p x j) ρ) =
      (if M.le n x then ((s (Gap.gap M x n)).option w X true j)
        else ((s x).option w X false j)) := by
  let i := coord M p x j
  let η : Context M (.num :: Γ) := ScopedEnv.cons i ρ
  let m := LFPNumTerm.add (shift.natT N) (shift.natT N)
  let a := divTerm m (shift.natT P) (.var .here)
  let b := remTerm m (shift.natT P) (.var .here)
  have h := shift_matches M ρ i
  have ha : a.eval E η = x := by
    simp only [a,m,η,Digit.div_spec,LFPNumTerm.eval,h.evalN]
    exact (Digit.decode M _ _ hx hj).1
  have hb : b.eval E η = j := by
    simp only [b,m,η,Digit.rem_spec,LFPNumTerm.eval,h.evalN]
    exact (Digit.decode M _ _ hx hj).2
  have he : (OpenFormula.leNum (shift.natT N) a).Realize E η ↔ M.le n x := by
    rw [OpenFormula.Realize,ha,h.evalN]
  simp only [fetch,slotAt]
  split
  · rename_i hn
    rw [Branch.cond_yes M _ _ _ _ (he.mpr hn),Request.option_spec,
      Request.subst_spec M J _ (h.pushN (Gap.term a (shift.natT N))),Gap.term_spec,ha,
      h.evalN,h.evalN,h.evalS,hb]
  · rename_i hn
    rw [Branch.cond_no M _ _ _ _ (mt he.mp hn),Request.option_spec,
      Request.subst_spec M J _ (h.pushN a),ha,h.evalN,h.evalS,hb]

theorem read_row {x j : M.Num} (hx : M.lt x (M.add n n)) (hj : M.lt j p) :
    Menu.rowAt M w p T x j = if M.le n x then (s (Gap.gap M x n)).option w X true j
      else (s x).option w X false j := by
  have h := fetch_spec M J W N P R ρ x j hx hj
  rw [Menu.rowAt,menu,Tabulate.term_spec,LFPNumTerm.eval,LFPNumTerm.eval]
  refine (Tabulate.atRow _ M _ _ _ (Raw.address M hx hj) ?_).trans h
  rw [h]
  split <;> exact Slot.fits ..

theorem support_row {i j : M.Num} (hi : M.lt i n) (hj : M.lt j p) :
    Menu.rowAt M w p T i j = (s i).option w X false j := by
  rw [read_row M J W N P R ρ (ltLe M hi (M.b8 n n)) hj,ite_eq_right (Sparse.lt_not_le M hi)]

theorem sign_row {i j : M.Num} (hi : M.lt i n) (hj : M.lt j p) :
    Menu.rowAt M w p T (M.add i n) j = (s i).option w X true j := by
  rw [addComm M i,read_row M J W N P R ρ (addStrictL M n hi) hj,ite_eq_left (M.b8 n i),
    addCancelL M (Gap.equation M (M.b8 n i))]

theorem build {r k : M.Num} (h : ∀ i, M.lt i n → (s i).valid w r k) (hp : M.le (M.add p r) k)
    (hs : ∀ i, M.lt i n → M.le (Sparse.overlap M w ((s i).support w) X) r) :
    Menu.valid M w r p n T := by
  intro i hi
  have hg := Slot.small _ w r k X (h i hi) hp (hs i hi)
  constructor
  · intro j hj
    rw [support_row M J W N P R ρ hi hj]; exact hg.1 _ hj
  intro a b v ha hb
  rw [support_row M J W N P R ρ hi ha,support_row M J W N P R ρ hi hb]
  exact hg.2 a b v ha hb

theorem force {r k : M.Num} (h : ∀ i, M.lt i n → (s i).valid w r k) (hp : M.le (M.add p r) k)
    (hs : ∀ i, M.lt i n → M.le (Sparse.overlap M w ((s i).support w) X) r)
    (Y V : M.Str) (hy : PolarScore.solved M w (num M 2) p n T Y)
    (hv : CleanSigned.extendsOn M w X Y V) :
    ∀ i, M.lt i n → (s i).success w V := by
  intro i hi
  obtain ⟨j,hj,hm⟩ := hy i hi
  rw [sign_row M J W N P R ρ hi hj,support_row M J W N P R ρ hi hj] at hm
  exact Slot.force _ w r k X (h i hi) hp (hs i hi) Y V ⟨j,hj,hm⟩ hv


end Batch


end FeasibleLowerBounds.Internal.Restriction
