module
public import FeasibleLowerBounds.TermTarget

/-! One threshold and one term for the first-order derivation, machine-time theorem, and semantic DAG refutation. -/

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
open Estimate Descent

variable {d ℓ a N : ℕ} {invert : Bool}

theorem holds (hp : Ground.Provable (Ordered.statement D Ordered.output d ℓ a invert N))
    (hn : N ≤ n) (hc : C.AC n d) (hg : C.gates.length ≤ n^ℓ) :
    (Ordered.conclusion D Ordered.output d ℓ a invert).Realize interp ρ := by
  have h := Ground.sound Std ρ hp
  unfold Ordered.statement at h
  erw [OpenFormula.Realize,OpenFormula.Realize,Estimate.literal_spec] at h
  erw [width,literal] at h
  specialize h hn
  erw [OpenFormula.Realize,OpenFormula.Realize,Descent.powTerm_spec] at h
  erw [gates C n,width C n,power] at h
  specialize h hg
  erw [OpenFormula.Realize,OpenFormula.Realize,OpenFormula.Realize,LFPNumTerm.eval,
    LFPNumTerm.eval,succ_le,Ordered.size_spec,Ordered.check_iff] at h
  erw [size,index,std_lt] at h
  exact h ⟨hc.1.1,ac C n hc⟩

theorem mismatch (ha : 2 ≤ a) (hc : C.Ordered n)
    (h : (Ordered.conclusion D Ordered.output d ℓ a invert).Realize interp ρ) :
    let x := DAG.read (Raw.pad n ((Raw.term d ℓ a invert).eval interp ρ))
    C.eval n x ≠ DAG.target a n invert x := by
  obtain ⟨hl,hy,he⟩ := (Ordered.conclusion_iff Std D Ordered.output d ℓ a invert ρ).mp h
  erw [width] at hl
  let y : ℕ := (Raw.term d ℓ a invert).eval interp ρ
  change C.eval n (DAG.read (Raw.pad n y)) ≠ DAG.target a n invert (DAG.read (Raw.pad n y))
  rw [read n y hl]
  intro e
  apply he
  erw [index,width]
  exact (agrees C n hc hy).trans ((iff_of_eq (congrArg (· = true) e)).trans (target n y ha invert).symm)

theorem certified (d ℓ a : ℕ) (invert : Bool) (ha : 2 ≤ a) :
    ∃ N : ℕ, Proves PV₁ (sentence (Ordered.statement D Ordered.output d ℓ a invert N)) ∧
      ComputableInPolyTime (Raw.refute d ℓ a invert) Raw.input encBits ∧
      (∀ x, (Raw.refute d ℓ a invert x).length = x.1.length) ∧
      ∀ (z : List Bool), N ≤ z.length → ∀ G : DAG, G.AC z.length d →
        G.gates.length ≤ z.length^ℓ →
        let x := DAG.read (Raw.refute d ℓ a invert (z,Raw.code (pack G z.length)))
        G.eval z.length x ≠ DAG.target a z.length invert x := by
  obtain ⟨N,hp⟩ := Ordered.certify D Ordered.output d ℓ a invert ha
  refine ⟨N,(lift_proof (by simp [Ordered.Six]) hp).mono fragment_subset,Raw.refuteFP ..,
    Raw.length _,?_⟩
  intro z hn G hc hg
  unfold Raw.refute
  rw [Raw.decode]
  exact mismatch G z.length ha hc.1 (holds G z.length hp hn hc hg)

end Bridge

end
end FeasibleLowerBounds.TermTime
