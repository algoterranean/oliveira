module
public import FeasibleLowerBounds.Table

/-! The positive graph branch. Exact enumeration of the transversals in the original order. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


open Encoding
variable {b k : ℕ}

def digits (f : Fin k → Fin b) := List.ofFn fun i => (f i).val

theorem enumerate (b k : ℕ) : (choices b k).map digits = tuples b k := by
  induction k with
  | zero => simp [choices,digits,tuples]
  | succ k ih =>
    have he : (List.finRange b).map Fin.val = List.range b := by
      apply List.ext_getElem <;> simp
    rw [choices,tuples,List.map_flatMap,← he,List.flatMap_map,← ih]
    apply List.flatMap_congr
    intro i _
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro f _
    simp [digits,List.ofFn_succ]

def slots (b k : ℕ) (xs : List ℕ) :=
  ((List.range k).map (fun i => i*b+xs.getD i 0)).toFinset

theorem slots_eq (f : Fin k → Fin b) : slots b k (digits f) = transversal f := by
  ext a
  simp only [slots,List.mem_toFinset,List.mem_map,List.mem_range,transversal,mem_image,
    mem_univ,true_and,slot]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,by simp [digits,List.getD_eq_getElem?_getD,hi]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,by simp [digits,List.getD_eq_getElem?_getD]⟩

theorem slotsFP (k : ℕ) : ComputableInPolyTime
    (fun p : ℕ × List ℕ => slots p.1 k p.2)
    (encProd encUnary (encList encUnary)) vEnc := by
  apply (setOf vertices).comp
    (g := fun p : ℕ × List ℕ => (List.range k).map (fun i => i*p.1+p.2.getD i 0))
  have h := ComputableInPolyTime.fst (encProd encUnary (encList encUnary)) encUnary
  apply ComputableInPolyTime.mapWithInput (f := fun (p : ℕ × List ℕ) i => i*p.1+p.2.getD i 0)
    (.const (List.range k))
  have hi := ComputableInPolyTime.snd (encProd encUnary (encList encUnary)) encUnary
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (hi.prod h.fst')).prod
      (h.snd'.listGetDWithInput hi 0))

theorem missingFP (k : ℕ) : ComputableInPolyTime
    (fun p : ℕ × Family => missing p.1 k p.2)
    (encProd encUnary fEnc) vEnc := by
  have hb := (ComputableInPolyTime.unary_div_const k).comp
    (ComputableInPolyTime.fst encUnary fEnc)
  have hl := ((tuplesFP k).comp hb).mapWithInput
    (f := fun (p : ℕ × Family) xs => slots (p.1/k) k xs)
    ((slotsFP k).comp ((hb.comp (.fst _ _)).prod (.snd _ _)))
  have hs := ComputableInPolyTime.fst (encProd encUnary fEnc) vEnc
  have hm := memFP families (.snd _ _) hs.snd'
  have hf := hl.findWithInput (test := fun (p : ℕ × Family) K => decide (K ∉ p.2))
    (by simp only [decide_not]; polytime)
  apply (hf.optionGetDWithInput (.const ∅)).of_enc_eq
  intro p
  simp only [missing,Function.comp_apply,← enumerate,List.map_map,Function.comp_def,slots_eq]

end FP
end FeasibleLowerBounds
