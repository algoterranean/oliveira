module
public import FeasibleLowerBounds.TermCertificate

/-! Exact domain of the guarded program on packed ordered DAGs. The internal depth test counts precisely the AND/OR levels. -/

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

theorem recover (hc : C.Ordered n) {d i : ℕ} (hi : i < s)
    (h : Ordered.depth Std D ρ d i) : C.Depth n d i := by
  have ho := ordered C n hc
  induction i using Nat.strongRecOn generalizing d with
  | ind i ih =>
    by_cases hb : n+2 ≤ i
    · have hl : Std.lt i (Std.add (Std.add ((Ordered.width D).eval interp ρ)
          (Internal.Small.num Std 2)) ((Ordered.gates D).eval interp ρ)) := by
        erw [size]; exact (std_lt ..).mpr hi
      by_cases hn : Std.bit K i
      · have hnot := ((neg C n hi).mp hn).2
        cases e : C.gate (i-(n+2)) with
        | neg j =>
          have hj := not_earlier C n hc hb hi e
          have hk := Nat.lt_trans hj hi
          have hx := (Ordered.depth_not Std D ρ ho hl hn d).mp h
          erw [size,pointer C n hi hk e] at hx
          exact .neg hb e (ih j hj hk hx)
        | _ => simp [e,isNot] at hnot
      have hg : ∀ j, C.gate (i-(n+2)) ≠ .neg j :=
        fun j e => hn ((neg C n hi).mpr ⟨hb,by simp [e,isNot]⟩)
      cases d with
      | zero =>
        erw [Ordered.depth,Ordered.at_source Std D ρ hl hn] at h
        erw [base] at h
        exact False.elim (h hb)
      | succ d =>
        have hx := (Ordered.depth_logic Std D ρ hl (by erw [base]; exact hb) hn d).mp h
        unfold Ordered.below at hx
        erw [size] at hx
        apply DAG.Depth.logic hb hg
        intro j hj
        have he := DAG.earlier hc hb hi hj
        have hk := Nat.lt_trans he hi
        exact ih j he hk (hx j ((std_lt ..).mpr hk) ((edge C n hi hk).mpr hj))
    exact .input (Nat.lt_of_not_ge hb)

theorem ac_iff (hc : C.Ordered n) (d : ℕ) : Ordered.ac Std D ρ d ↔ C.AC n d := by
  refine ⟨fun h => ⟨hc,?_⟩,ac C n⟩
  intro i hi
  exact recover C n hc hi (h.2 i (by erw [size]; exact (std_lt ..).mpr hi))

theorem valid_iff (z : List Bool) (hc : C.Ordered z.length) (d ℓ N : ℕ) :
    Raw.valid d ℓ N (z,Raw.code (pack C z.length)) ↔
      N ≤ z.length ∧ C.gates.length ≤ z.length^ℓ ∧ C.AC z.length d := by
  refine ⟨?_,fun h => accepts C h.1 h.2.2 h.2.1⟩
  intro h
  have he := h.2.2
  simp only [Raw.read,Raw.decoder.decode_enc] at he
  obtain ⟨hn,hg,_,ha⟩ := he
  erw [OpenFormula.Realize,Estimate.literal_spec,width C z.length,literal] at hn
  erw [OpenFormula.Realize,Descent.powTerm_spec,gates C z.length,width C z.length,power] at hg
  exact ⟨hn,hg,(ac_iff C _ hc d).mp ((Ordered.check_iff Std D _ d).mp ha)⟩

end Bridge

end
end FeasibleLowerBounds.TermTime
