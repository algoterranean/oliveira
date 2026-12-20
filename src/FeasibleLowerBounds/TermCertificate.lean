module
public import FeasibleLowerBounds.TermSymbol

/-! Independent polynomial-time verification of an assignment and the original gate bits. Checking does not use a depth bound, threshold, or restriction algorithm. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

namespace Certificate
open FeasibleLowerBounds.Internal FeasibleLowerBounds.Internal.Restriction
open FeasibleLowerBounds.Parity (DAG)

abbrev Submission := Raw.Input × ℕ × ℕ
def encoding := encProd Raw.input (encProd encNat encNat)
def accept (a : ℕ) (invert : Bool) (u : Submission) :=
  (Named.check a invert).Realize interp (Named.extend Std (Raw.read u.1) u.2.1 u.2.2)

def check (a : ℕ) (invert : Bool) (u : Submission) := decide (accept a invert u)

theorem checkFP (a : ℕ) (invert : Bool) :
    ComputableInPolyTime (check a invert) encoding encBool := by
  have h := Raw.feasible.comp (fst Raw.input (encProd encNat encNat))
  have v := snd Raw.input (encProd encNat encNat)
  exact formula (Named.check a invert) ((h.consS v.snd').consS v.fst')

variable {d ℓ a N b : ℕ} {invert : Bool}

theorem produced (h : Named.Result d ℓ a invert N b) {x : Raw.Input} (hv : Raw.valid d ℓ N x) :
    check a invert (x,ofBits (Raw.guarded d ℓ a invert N x),Agreement.trace d ℓ a invert x) = true := by
  obtain ⟨e,hc⟩ := Agreement.accepted d ℓ a invert h hv
  rw [e,check,decide_eq_true_eq]
  exact hc

open Bridge

variable (z : List Bool) (C : DAG)
local notation "n" => z.length
local notation "ρ" => Raw.data z.length (pack C z.length)
local notation "c" => (z,Raw.code (pack C z.length))

theorem exact_test (ha : 2 ≤ a) (hc : C.Ordered n) (x y : ℕ) :
    check a invert (c,x,y) = true ↔
      x.size ≤ n ∧ Ordered.evaluates Std Ordered.matrix ρ x y ∧
        C.eval n x.testBit ≠ DAG.target a n invert x.testBit := by
  simp only [check,decide_eq_true_eq,accept,Raw.read,Raw.decoder.decode_enc]
  erw [Named.check_iff,Bridge.width C n,Bridge.index C n,Bridge.target n x ha]
  refine and_congr Iff.rfl (and_congr_right fun he => not_congr ?_)
  erw [agrees C n hc he]
  exact Bool.eq_iff_iff.symm

theorem sound (ha : 2 ≤ a) (hc : C.Ordered n) {x y : ℕ}
    (h : check a invert (c,x,y) = true) :
    let v := DAG.read (Raw.pad n x)
    C.eval n v ≠ DAG.target a n invert v := by
  obtain ⟨hl,_,he⟩ := (exact_test z C ha hc x y).mp h
  rw [read n x hl]
  exact he

theorem complete (ha : 2 ≤ a) (hc : C.Ordered n) (x : ℕ) (hx : x.size ≤ n)
    (he : C.eval n x.testBit ≠ DAG.target a n invert x.testBit) :
    ∃ y, check a invert (c,x,y) = true :=
  ⟨values C n x,(exact_test z C ha hc x _).mpr ⟨hx,evaluates C n hc x,he⟩⟩


def report (d ℓ a : ℕ) (invert : Bool) (N : ℕ) (x : Raw.Input) :=
  (Raw.guarded d ℓ a invert N x,if Raw.valid d ℓ N x then Agreement.trace d ℓ a invert x else 0)

def replay (a : ℕ) (invert : Bool) (p : Raw.Input × List Bool × ℕ) :=
  decide (p.2.1.length = p.1.1.length) && check a invert (p.1,ofBits p.2.1,p.2.2)

def reportEncoding := encProd encBits encNat

theorem reportFP (d ℓ a : ℕ) (invert : Bool) (N : ℕ) :
    ComputableInPolyTime (report d ℓ a invert N) Raw.input reportEncoding := by
  have ht := (Agreement.pairFP d ℓ a invert).snd'
  have hs := ComputableInPolyTime.ite (Raw.validFP d ℓ N) ht (.const 0)
  apply ((Raw.guardedFP d ℓ a invert N).prod hs).of_enc_eq
  intro x
  simp [report,reportEncoding]

theorem replayFP (a : ℕ) (invert : Bool) :
    ComputableInPolyTime (replay a invert) (encProd Raw.input reportEncoding) encBool := by
  have h := snd Raw.input (encProd encBits encNat)
  have hu := fst Raw.input (encProd encBits encNat)
  have he := decide_eq' (length_bits.comp h.fst') (length_bits.comp hu.fst')
  exact bool_and.comp (he.prod ((checkFP a invert).comp (hu.prod ((bitsToNat.comp h.fst').prod h.snd'))))

theorem replay_report (h : Named.Result d ℓ a invert N b) {x : Raw.Input} (hv : Raw.valid d ℓ N x) :
    replay a invert (x,report d ℓ a invert N x) = true := by
  simp only [report,ite_eq_left hv,replay,h.binary.length,decide_true,Bool.true_and]
  exact produced h hv


theorem decode (l : List Bool) : DAG.read l = (ofBits l).testBit := by
  funext i
  induction l generalizing i with
  | nil => simp [DAG.read,ofBits]
  | cons b l ih =>
    change DAG.read (b :: l) i = (Nat.bit b (ofBits l)).testBit i
    cases i with
    | zero => simp [DAG.read]
    | succ i =>
      rw [Nat.testBit_bit_succ]
      exact ih i

theorem replay_sound (ha : 2 ≤ a) (hc : C.Ordered n) {l : List Bool} {y : ℕ}
    (h : replay a invert (c,l,y) = true) :
    l.length = n ∧ C.eval n (DAG.read l) ≠ DAG.target a n invert (DAG.read l) := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [decode]
  exact ⟨h.1,((exact_test z C ha hc _ _).mp h.2).2.2⟩

/-- Both clocks include all decoding and encoding. The result component contains
the first-order derivation and disagreement with the original DAG evaluator. -/
theorem verified (d ℓ a : ℕ) (invert : Bool) (ha : 2 ≤ a) :
    ∃ N b u v : ℕ, Named.Result d ℓ a invert N b ∧
      ComputableInTimeAndSpaceOfLength (report d ℓ a invert N) Raw.input reportEncoding
        (fun m => (m+2)^u) (fun m => (m+2)^u) ∧
      ComputableInTimeAndSpaceOfLength (replay a invert) (encProd Raw.input reportEncoding) encBool
        (fun m => (m+2)^v) (fun m => (m+2)^v) ∧
      ∀ x, Raw.valid d ℓ N x → replay a invert (x,report d ℓ a invert N x) = true := by
  obtain ⟨N,b,h⟩ := Named.result d ℓ a invert ha
  obtain ⟨u,hu⟩ := clock (reportFP d ℓ a invert N)
  obtain ⟨v,hv⟩ := clock (replayFP a invert)
  exact ⟨N,b,u,v,h,hu,hv,fun _ => replay_report h⟩

end Certificate

end
end FeasibleLowerBounds.TermTime
