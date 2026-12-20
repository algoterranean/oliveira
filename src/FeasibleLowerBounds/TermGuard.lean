module
public import FeasibleLowerBounds.TermSize

/-! Total binary wrapper. Reject noncanonical framing, oversized fields and failed arithmetic or circuit tests with exactly n zero bits. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

namespace Raw
open FeasibleLowerBounds.Internal FeasibleLowerBounds.Internal.Restriction
open Estimate Descent
local notation "M" => Ordered.matrix

def premise (d ℓ N : ℕ) : OpenFormula Ordered.Six :=
  .and (.leNum (literal N) Ordered.matrix.width) (.and (.leNum Ordered.matrix.gates (powTerm Ordered.matrix.width ℓ))
    (.and (.leNum (.add Ordered.output .one) Ordered.matrix.size) (Ordered.matrix.check d)))

def fits : OpenFormula Ordered.Six :=
  .and (.leNum (.len Ordered.matrix.edges) (.mul Ordered.matrix.size Ordered.matrix.size))
    (.and (.leNum (.len Ordered.matrix.neg) Ordered.matrix.size) (.leNum (.len Ordered.matrix.conj) Ordered.matrix.size))

variable (d ℓ a : ℕ) (invert : Bool) (N : ℕ)

def valid (x : Input) :=
  code (decoder.decode x.2) = x.2 ∧ fits.Realize interp (read x) ∧
    (premise d ℓ N).Realize interp (read x)

def guarded (x : Input) :=
  if valid d ℓ N x then refute d ℓ a invert x else pad x.1.length 0

theorem validFP : Test input (valid d ℓ N) := by
  have hc := decoder.computableInPolyTime.comp (snd encBits encBits)
  have he : ComputableInPolyTime (fun x : Input => code (decoder.decode x.2)) input encBits :=
    hc.of_enc_eq (fun _ => rfl)
  have hf : Test input (fun x : Input => code (decoder.decode x.2) = x.2) :=
    Test.of_bool (decide_eq' he (snd encBits encBits)) (by simp)
  exact hf.conj ((formula fits feasible).conj (formula (premise d ℓ N) feasible))

theorem guardedFP : ComputableInPolyTime (guarded d ℓ a invert N) input encBits := by
  have hz : ComputableInPolyTime (fun x : Input => pad x.1.length 0) input encBits :=
    padFP (length_bits.comp (fst encBits encBits)) (.const 0)
  apply (ComputableInPolyTime.ite (validFP d ℓ N) (refuteFP d ℓ a invert) hz).of_enc_eq
  intro x
  simp [guarded]

theorem rejected {x : Input} (h : ¬valid d ℓ N x) :
    guarded d ℓ a invert N x = List.replicate x.1.length false := by
  have e : (0 : ℕ).testBit = fun _ => false := by funext i; simp
  simp [guarded,h,pad,e,List.map_const']

theorem padded (x : Input) : (guarded d ℓ a invert N x).length = x.1.length := by
  by_cases h : valid d ℓ N x
  · rw [guarded,ite_eq_left h]; exact length _ _
  rw [rejected d ℓ a invert N h,List.length_replicate]

theorem accepted (hp : Ground.Provable (Ordered.statement M Ordered.output d ℓ a invert N))
    {x : Input} (h : valid d ℓ N x) :
    (Ordered.conclusion M Ordered.output d ℓ a invert).Realize interp (read x) ∧
      ofBits (guarded d ℓ a invert N x) = (term d ℓ a invert).eval interp (read x) := by
  have he := h.2.2
  have hc := Ground.sound Std (read x) hp he.1 he.2.1 he.2.2
  refine ⟨hc,?_⟩
  rw [guarded,ite_eq_left h]
  apply pad_eq
  have hl := ((Ordered.conclusion_iff Std M Ordered.output d ℓ a invert (read x)).mp hc).1
  have e : (Ordered.width M).eval interp (read x) = x.1.length := Word.BinaryWord.usize _
  erw [e] at hl
  exact hl

end Raw

end
end FeasibleLowerBounds.TermTime
