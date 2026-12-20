module
public import FeasibleLowerBounds.Requests

/-! Polynomial-time construction of the full row-major refuting graph from raw binary inputs. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


open Encoding

def graphBit (r n : ℕ) (q : Raw) (i j : ℕ) :=
  let p := r^r * rounds r n
  let d := table r n (p+r) q.1
  let F := lookup d.1 q.2
  if F = ∅ then (Answer.clique (missing n (r+1) d.2.1)).edge i j
  else (Answer.partition (colorAt r n p (firstRow F) d.2.2)).edge i j

theorem graphBit_eq {n s r : ℕ} (hr : 2 ≤ r) (C : Circuit n s) (i j : ℕ) :
    graphBit r n (gates C.net, put C.out) i j = (refute r hr C).edge i j := by
  have hp : 2 ≤ r^r*rounds r n+r := by omega
  have hl := (build hr hp C.net).legal
  simp only [graphBit,table_eq hr hp,pack,lookup_eq,color_eq hl,refute,select]
  split <;> rfl

variable {γ : Type} {enc : γ ↪ Wd} {n i j : γ → ℕ} {q : γ → Raw}

theorem graphBitFP (r : ℕ) (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc cEnc) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => graphBit r (n x) (q x) (i x) (j x)) enc encBool := by
  unfold cEnc at hq
  have hsz := ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp hn)
  have hp : ComputableInPolyTime (fun x => r^r * rounds r (n x)) enc encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const (r^r)).prod
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const (2*(r+1))).prod hsz)))
  have hd := tableFP r hn (ComputableInPolyTime.unary_add.comp (hp.prod (.const r))) hq.fst'
  have hf := lookupFP hd.fst' hq.snd'
  have htest := hf.beq (.const ∅)
  have hm := (missingFP (r+1)).comp (hn.prod hd.snd'.fst')
  have h₁ := memFP vertices hi hm
  have h₂ := memFP vertices hj hm
  have h₃ := colorFP r hn hp (firstFP.comp hf) hd.snd'.snd' hi
  have h₄ := colorFP r hn hp (firstFP.comp hf) hd.snd'.snd' hj
  have hpos := (ComputableInPolyTime.bool_not.comp (hi.beq hj)).bool_and' (h₁.bool_and' h₂)
  have hneg := ComputableInPolyTime.bool_not.comp (h₃.beq h₄)
  apply (htest.ite hpos hneg).of_enc_eq
  intro x
  simp only [graphBit,Answer.edge,beq_iff_eq,Function.comp_apply,Bool.decide_and,decide_not]
  have he (a b : ℕ) : (a == b) = decide (a = b) := Bool.eq_iff_iff.mpr (by simp)
  simp only [he]

theorem edgeFP (k : ℕ) (hk : 3 ≤ k) {z w : γ → Word}
    (hz : ComputableInPolyTime z enc encBits) (hw : ComputableInPolyTime w enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => (run k hk (z x) (w x)).edge (i x) (j x)) enc encBool := by
  have hn := Decoder.unary.computableInPolyTime.comp hz
  have hm := monFP.comp (hz.prod hw)
  have h := graphBitFP (k-1) hn (cDecoder.computableInPolyTime.comp hw) hi hj
  apply (hm.ite h (.const false)).of_enc_eq
  intro x
  change encBool ((run k hk (z x) (w x)).edge (i x) (j x)) =
    encBool (if mon (z x,w x) then graphBit (k-1) (z x).length
      (cDecoder.decode (w x)) (i x) (j x) else false)
  rw [mon_spec,run]
  cases he : read (z x).length (w x) with
  | none => simp [Answer.edge]
  | some a =>
    obtain ⟨s,C⟩ := a
    have hh : write C = w x := write_read he
    have hd : cDecoder.decode (w x) = (gates C.net,put C.out) := by
      rw [← hh,write,Decoder.decode_enc]
    simp only [hd,Option.isSome_some,↓reduceIte,graphBit_eq (show 2 ≤ k-1 by omega),R]

end FP

namespace Encoding
open FP

/-- A multitape polynomial-time certificate for the entire graph selector,
    with no promise on its two input words. -/
theorem outputFP (k : ℕ) (hk : 3 ≤ k) :
    ComputableInPolyTime (fun p : Word × Word => output k hk p.1 p.2)
      (encProd encBits encBits) encBits := by
  have hn := Decoder.unary.computableInPolyTime.comp
    (ComputableInPolyTime.fst encBits encBits)
  have hr := hn.unary_range'
  have hm : ComputableInPolyTime (fun p : Word × Word =>
      matrix p.1.length (run k hk p.1 p.2)) (encProd encBits encBits)
        (encList (encList encBool)) := by
    apply hr.mapWithInput (f := fun p i =>
      (List.range p.1.length).map fun j => (run k hk p.1 p.2).edge i j)
    apply (hr.comp (.fst _ encUnary)).mapWithInput
      (f := fun p j => (run k hk p.1.1 p.1.2).edge p.2 j)
    have hh := ComputableInPolyTime.fst
      (encProd (encProd encBits encBits) encUnary) encUnary
    exact edgeFP k hk hh.fst'.fst' hh.fst'.snd' hh.snd' (.snd _ _)
  exact ComputableInPolyTime.listToBits.comp ((ComputableInPolyTime.flatten encBool).comp hm)

theorem feasible_refuter (k : ℕ) (hk : 3 ≤ k) :
    ∃ R : Word × Word → Word, ComputableInPolyTime R (encProd encBits encBits) encBits ∧
      ∀ z w, (R (z,w)).length = z.length*z.length ∧
        (eligible k z w = true → mismatch k z w (R (z,w)) = true) :=
  ⟨_,outputFP k hk,fun z w => ⟨output_length k hk z w,word_theorem k hk z w⟩⟩


open Filter

/-- The fixed-power consequence over encoded circuits. The selector is
fixed before the vertex count and before the circuit. -/
theorem feasible_powers (ℓ : ℕ) :
    ∃ R : Word × Word → Word, ComputableInPolyTime R (encProd encBits encBits) encBits ∧
      ∃ N, ∀ z w : Word, N ≤ z.length → mon (z,w) = true → count w ≤ z.length^ℓ →
        (R (z,w)).length = z.length*z.length ∧
        mismatch (max 2 ℓ + 1) z w (R (z,w)) = true := by
  let q := max 2 ℓ
  obtain ⟨R,hp,h⟩ := feasible_refuter (q+1) (by unfold q; omega)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (log_saving (constant q) (q+1))
  refine ⟨R,hp,max N (threshold q),?_⟩
  intro z w hn hm hs
  obtain ⟨hn,ht⟩ := max_le_iff.mp hn
  refine ⟨(h z w).1,(h z w).2 ?_⟩
  simp only [eligible,Nat.add_sub_cancel,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨ht,hm⟩,?_⟩
  have hb := hN _ hn
  have hz := Nat.zero_lt_of_lt hb
  rw [Nat.mul_right_comm,pow_succ z.length,Nat.mul_comm (z.length^q)]
  exact Nat.mul_lt_mul_of_lt_of_le hb
    (hs.trans (Nat.pow_le_pow_right hz (le_max_right _ _))) (by positivity)

end Encoding

end FeasibleLowerBounds
