module
public import FeasibleLowerBounds.SignedNetworkProof

/-! An ordered NOT scan. Columns below the wire count encode the source, and the last column stores the accumulated sign. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Chain
open Link
abbrev Args := [Sort2.num,.str,.str]
abbrev Stage := Sort2.num :: .str :: Args
def n : LFPNumTerm Stage := .var (.there (.there .here))
def i : LFPNumTerm Stage := .var .here
def prev : LFPStrTerm Stage := .svar (.there .here)
def neg : LFPStrTerm Stage := .svar (.there (.there (.there .here)))
def edges : LFPStrTerm Stage := .svar (.there (.there (.there (.there .here))))

def pointer (W : LFPNumTerm Γ) (T : LFPStrTerm Γ) (I : LFPNumTerm Γ) :=
  Count.firstTerm (rowTerm T W I) W

def flipTerm (W : LFPNumTerm Γ) (X : LFPStrTerm Γ) : LFPStrTerm Γ :=
  let σ := Weighted.Data.shift (Γ := Γ)
  Mark.term (.add W .one) (Network.xorTest (.eqNum (.var .here) (σ.natT W))
    (.bit (σ.strT X) (.var .here)))

def next : LFPStrTerm Stage :=
  let m := LFPNumTerm.add n .one
  Branch.cond (.bit neg i) (flipTerm n (rowTerm prev m (pointer n edges i)))
    (Flip.put m (Partial.ones .zero) i)

def loop : Loop Args where
  init := Partial.ones .zero
  step := Append.term (.add n .one) i prev next
  cap := .mul (.add (.var .here) .one) (.add (.var (.there .here)) .one)

def env (W : LFPNumTerm Γ) (K T : LFPStrTerm Γ) :=
  ((Sub.empty.pushS T).pushS K).pushN W

def term (W : LFPNumTerm Γ) (K T : LFPStrTerm Γ) (I : LFPNumTerm Γ) :=
  loop.state I (env W K T)

variable (s : M.Num) (K T : M.Str)
local notation "m" => M.add s M.one
local notation "E" => M.toLFPInterp
def data : Context M Args := ScopedEnv.cons s (ScopedEnv.cons K (Count.on M T))
local notation "ρ" => data M s K T

def child (a : M.Num) := Count.first M (row M T s a) s
def state (a : M.Num) := loop.value M ρ a
def atRow (a : M.Num) := row M (state M s K T s) m a
def stage (a : M.Num) : Context M Stage := ScopedEnv.cons a
  (ScopedEnv.cons (state M s K T a) ρ)

theorem pointer_spec (W : LFPNumTerm Γ) (A : LFPStrTerm Γ) (I : LFPNumTerm Γ) (η : Context M Γ) :
    (pointer W A I).eval E η = child M (W.eval E η) (A.eval E η) (I.eval E η) := by
  rfl

theorem term_spec (W : LFPNumTerm Γ) (B A : LFPStrTerm Γ) (I : LFPNumTerm Γ) (η : Context M Γ) :
    (term W B A I).eval E η = state M (W.eval E η) (B.eval E η) (A.eval E η) (I.eval E η) := by
  have h := (((Sub.empty_match M η).pushS A).pushS B).pushN W
  rw [term,Loop.state,LFPStrTerm.eval,env,h.tuple]
  rfl

theorem flip_iff (W : LFPNumTerm Γ) (B : LFPStrTerm Γ) (η : Context M Γ)
    {v : M.Num} (hv : M.lt v (M.add (W.eval E η) M.one)) :
    M.bit ((flipTerm W B).eval E η) v ↔ Network.toggle (v = W.eval E η) (M.bit (B.eval E η) v) := by
  rw [flipTerm,Mark.spec,Mark.bit,LFPNumTerm.eval,LFPNumTerm.eval,and_iff_right hv,
    Network.xor_iff,OpenFormula.Realize,OpenFormula.Realize,(Weighted.Data.shift_matches M η v).evalN,
    (Weighted.Data.shift_matches M η v).evalS]
  rfl

theorem update (a : M.Num) :
    state M s K T (M.add a M.one) =
      Append.write M m a (state M s K T a) (next.eval E (stage M s K T a)) := by
  have h : loop.update M ρ a (state M s K T a) =
      Append.write M m a (state M s K T a) (next.eval E (stage M s K T a)) :=
    Append.term_spec M _ _ _ _ (stage M s K T a)
  refine (loop.transition M ρ a ?_).trans h
  rw [← show state M s K T a = loop.value M ρ a from rfl,h]
  exact Append.length M _ _ _ _

end Chain


end FeasibleLowerBounds.Internal.Restriction
