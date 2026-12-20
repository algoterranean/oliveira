module
public import FeasibleLowerBounds.TermGuard

/-! The expanded parity and fixed-modulus results, with binary validation and a single external threshold for the machine and first-order proof. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

namespace Bridge
open FeasibleLowerBounds.Internal.Restriction
open FeasibleLowerBounds.Internal.Word.BinaryWord (unary usize)
open FeasibleLowerBounds.Parity (DAG Gate)
open FeasibleLowerBounds.Internal
variable (C : DAG) (n : ℕ)
local notation "s" => C.limit n
local notation "D" => Ordered.matrix
local notation "ρ" => Raw.data n (pack C n)
local notation "T" => Prod.fst (Prod.snd (pack C n))
local notation "K" => Prod.fst (Prod.snd (Prod.snd (pack C n)))
local notation "A" => Prod.fst (Prod.snd (Prod.snd (Prod.snd (pack C n))))

open Word.Bootstrap.Jerabek (PV₁ fragment_subset)
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem fits : Raw.fits.Realize interp ρ := by
  have h : Ordered.matrix.size.eval interp ρ = s := (Ordered.size_spec Std D ρ).trans (size C n)
  let w : ℕ := Ordered.matrix.size.eval interp ρ
  change Nat.size T ≤ w*w ∧ Nat.size K ≤ w ∧ Nat.size A ≤ w
  have e : w = s := h
  rw [e]
  exact ⟨mask_le ..,mask_le ..,mask_le ..⟩

theorem premise {d ℓ N : ℕ} (hn : N ≤ n) (hc : C.AC n d) (hg : C.gates.length ≤ n^ℓ) :
    (Raw.premise d ℓ N).Realize interp ρ := by
  refine ⟨?_,?_,?_,(Ordered.check_iff Std D ρ d).mpr (ac C n hc)⟩
  · erw [OpenFormula.Realize,Estimate.literal_spec,width C n,literal]
    exact hn
  · erw [OpenFormula.Realize,Descent.powTerm_spec,gates C n,width C n,power]
    exact hg
  erw [OpenFormula.Realize,LFPNumTerm.eval,LFPNumTerm.eval,succ_le,Ordered.size_spec,size,index,std_lt]
  exact hc.1.1

theorem accepts {z : List Bool} {d ℓ N : ℕ} (hn : N ≤ z.length) (hc : C.AC z.length d)
    (hg : C.gates.length ≤ z.length^ℓ) :
    Raw.valid d ℓ N (z,Raw.code (pack C z.length)) := by
  simp only [Raw.valid,Raw.read,Raw.decoder.decode_enc]
  exact ⟨trivial,fits C _,premise C _ hn hc hg⟩

/-- The same N occurs in the six-word sentence and the tested binary program.
The two semantic clauses concern arbitrary accepted matrices and ordinary DAGs respectively. -/
structure Verified (d ℓ a : ℕ) (invert : Bool) (N b : ℕ) : Prop where
  universal : (sentence (Ordered.statement D Ordered.output d ℓ a invert N)).IsUniversal
  derivation : Proves PV₁ (sentence (Ordered.statement D Ordered.output d ℓ a invert N))
  models : ∀ (B : VPVModel.{0}) (η : Context B Ordered.Six),
    (Ordered.statement D Ordered.output d ℓ a invert N).Realize B.toLFPInterp η
  machine : ComputableInTimeAndSpaceOfLength (Raw.guarded d ℓ a invert N) Raw.input encBits
    (fun m => (m+2)^b) (fun m => (m+2)^b)
  length : ∀ x, (Raw.guarded d ℓ a invert N x).length = x.1.length
  rejected : ∀ x, ¬Raw.valid d ℓ N x →
    Raw.guarded d ℓ a invert N x = List.replicate x.1.length false
  accepted : ∀ x, Raw.valid d ℓ N x →
    (Ordered.conclusion D Ordered.output d ℓ a invert).Realize interp (Raw.read x) ∧
    ofBits (Raw.guarded d ℓ a invert N x) = (Raw.term d ℓ a invert).eval interp (Raw.read x)
  correct : ∀ (z : List Bool), N ≤ z.length → ∀ G : DAG, G.AC z.length d →
    G.gates.length ≤ z.length^ℓ →
    let x := DAG.read (Raw.guarded d ℓ a invert N (z,Raw.code (pack G z.length)))
    G.eval z.length x ≠ DAG.target a z.length invert x

theorem verify (d ℓ a : ℕ) (invert : Bool) (ha : 2 ≤ a) :
    ∃ N b : ℕ, Verified d ℓ a invert N b := by
  obtain ⟨N,hp⟩ := Ordered.certify D Ordered.output d ℓ a invert ha
  obtain ⟨b,hb⟩ := clock (Raw.guardedFP d ℓ a invert N)
  refine ⟨N,b,universal _,(lift_proof (by simp [Ordered.Six]) hp).mono fragment_subset,
    fun B η => Ground.sound B η hp,hb,Raw.padded d ℓ a invert N,
    fun _ => Raw.rejected d ℓ a invert N,
    fun _ => Raw.accepted d ℓ a invert N hp,?_⟩
  intro z hn G hc hg
  rw [Raw.guarded,ite_eq_left (accepts G hn hc hg),Raw.refute,Raw.decode]
  exact mismatch G z.length ha hc.1 (holds G z.length hp hn hc hg)

/-- Theorem 1.1. Odd Hamming weight is the complement of divisibility by two. -/
theorem parity (d ℓ : ℕ) : ∃ N b : ℕ, Verified d ℓ 2 true N b :=
  verify d ℓ 2 true (by decide)

/-- Corollary 3.1. The target is divisibility by the fixed modulus. -/
theorem modular (d ℓ a : ℕ) (ha : 2 ≤ a) : ∃ N b : ℕ, Verified d ℓ a false N b :=
  verify d ℓ a false ha

end Bridge

end
end FeasibleLowerBounds.TermTime
