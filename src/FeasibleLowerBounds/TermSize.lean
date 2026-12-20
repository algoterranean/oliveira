module
public import FeasibleLowerBounds.TermCertified

/-! A quadratic input bound in the number of wires, including framing. Polynomial clocks cover every input length, including exceptional small lengths. -/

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

theorem mask_le (k : ℕ) (p : ℕ → Prop) : (mask k p).size ≤ k := by
  rw [Nat.size_le]
  by_cases h : mask k p = 0
  · rw [h]; exact Nat.two_pow_pos _
  apply (Nat.log2_lt h).mp
  have e := Nat.testBit_log2 h
  unfold mask at e
  exact (encode_bit .. |>.mp e).1

theorem packed_size (hc : C.Ordered n) (z : List Bool) (hz : z.length = n) :
    (Raw.input (z,Raw.code (pack C n))).length ≤ 2*s*s + 7*s + 5 := by
  have l (k : ℕ) (p : ℕ → Prop) : (encNat (mask k p)).length ≤ k :=
    (Nat.size_eq_bits_len _).le.trans (mask_le k p)
  have u (k : ℕ) : (encUnary k).length = k := List.length_replicate ..
  unfold Raw.input Raw.code pack
  have b (x : List Bool) : (encBits x).length = x.length := rfl
  simp only [length_encProd,b,u]
  have h₁ := l (s*s) (fun a => a%s ∈ (C.gate (a/s-(n+2))).inputs)
  have h₂ := l s (fun i => n+2 ≤ i ∧ isNot (C.gate (i-(n+2))))
  have h₃ := l s (fun i => isAnd (C.gate (i-(n+2))))
  have h₄ : (encBits z).length = n := hz
  have h₅ := hc.1
  have h₆ : n+2+C.gates.length = s := rfl
  rw [Nat.mul_assoc 2]
  omega

theorem cap {f : ℕ → ℕ} (hf : Cslib.PolynomiallyBounded f) :
    ∃ b : ℕ, ∀ m, f m ≤ (m+2)^b := by
  obtain ⟨d,h⟩ := hf
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp h
  let u := (Finset.range k).sup f
  refine ⟨max u d,?_⟩
  intro m
  by_cases h : k ≤ m
  · exact (hk m h).trans ((Nat.pow_le_pow_left (Nat.le_add_right m 2) d).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
  have hu : f m ≤ u := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_of_not_ge h))
  exact hu.trans (Nat.le_trans Nat.lt_two_pow_self.le ((Nat.pow_le_pow_left (by omega) u).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left ..))))

theorem clock {f : α → β} (h : ComputableInPolyTime f enc enc') :
    ∃ b : ℕ, ComputableInTimeAndSpaceOfLength f enc enc' (fun m => (m+2)^b) (fun m => (m+2)^b) := by
  obtain ⟨t,r,ht,hr,hm⟩ := h.exists_bounds
  obtain ⟨i,hi⟩ := cap ht
  obtain ⟨j,hj⟩ := cap hr
  exact ⟨max i j,hm.mono
    (fun x => (hi _).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    (fun x => (hj _).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))⟩

end Bridge

end
end FeasibleLowerBounds.TermTime
