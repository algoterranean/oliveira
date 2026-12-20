module
public import FeasibleLowerBounds.Reduction

/-! Polynomial-time raw gates and reference lookup for the approximation table. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


open Encoding
variable {γ : Type} {e : γ ↪ Wd} {n s r P : ℕ} {ff gg : γ → Family}

theorem unionsFP (hf : ComputableInPolyTime ff e fEnc)
    (hg : ComputableInPolyTime gg e fEnc) :
    ComputableInPolyTime (fun x => unions (ff x) (gg x)) e fEnc := by
  have h := ((listOf families).comp hf).flatMapWithInput
    (f := fun x S => (rows (gg x)).map (fun T => S ∪ T)) (encB := vEnc)
    (by
      apply (((listOf families).comp hg).comp (.fst _ vEnc)).mapWithInput
        (f := fun p T => p.2 ∪ T)
      exact unionFP vertices (ComputableInPolyTime.fst _ _).snd' (.snd _ _))
  apply ((setOf families).comp h).of_enc_eq
  intro x
  congr 1
  ext S
  simp [unions,List.mem_flatMap,rows,Sorter.lst]
  grind

theorem lost_eq (F G : Family) :
    lost r F G .meet = (unions F G).filter (fun S => S.card = r+1) := by
  ext
  simp [lost,pairs,unions]
  grind

theorem rawFP (r : ℕ) {b : γ → Bool} (hb : ComputableInPolyTime b e encBool)
    (hf : ComputableInPolyTime ff e fEnc) (hg : ComputableInPolyTime gg e fEnc) :
    ComputableInPolyTime (fun x => raw r (ff x) (gg x) (op (b x))) e fEnc := by
  have hh := filterFP families (unionsFP hf hg) (fun _ S => S.card ≤ r)
    (ComputableInPolyTime.unary_le.comp ((cardFP vertices (.snd _ _)).prod (.const _)))
  apply (hb.ite hh (unionFP families hf hg)).of_enc_eq
  intro x
  cases b x <;> rfl

theorem lostFP (r : ℕ) {b : γ → Bool} (hb : ComputableInPolyTime b e encBool)
    (hf : ComputableInPolyTime ff e fEnc) (hg : ComputableInPolyTime gg e fEnc) :
    ComputableInPolyTime (fun x => lost r (ff x) (gg x) (op (b x))) e fEnc := by
  have hh := filterFP families (unionsFP hf hg) (fun _ S => S.card = r+1)
    (by
      have hc := cardFP vertices (ComputableInPolyTime.snd e vEnc)
      polytime)
  apply (hb.ite hh (.const ∅)).of_enc_eq
  intro x
  cases b x <;> simp [op,lost_eq]
  rfl

def lookup (v : List Family) (a : Address) : Family :=
  if a.1 = 0 then ∅ else if a.1 = 1 then {∅}
  else if a.1 = 2 then v.getD a.2 ∅ else {{a.1-3,a.2}}

theorem lookup_eq (v : Fin s → Family) (x : Wire n s) :
    lookup (List.ofFn v) (put x) = x.terms v := by
  cases x <;> simp [lookup,put,Wire.terms,List.getD_eq_getElem?_getD]

theorem lookupFP {v : γ → List Family} {a : γ → Address}
    (hv : ComputableInPolyTime v e (encList fEnc))
    (ha : ComputableInPolyTime a e aEnc) :
    ComputableInPolyTime (fun x => lookup (v x) (a x)) e fEnc := by
  unfold aEnc at ha
  have hi := ha.fst'
  have hj := ha.snd'
  have hg := hv.listGetDWithInput hj ∅
  have h₁ := ComputableInPolyTime.unary_sub.comp (hi.prod (.const 3))
  have he : ComputableInPolyTime (fun x => ({({(a x).1 - 3,(a x).2} : VSet)} : Family))
      e fEnc :=
    insertFP families (insertFP vertices h₁ (insertFP vertices hj (.const ∅))) (.const ∅)
  polytime [lookup]

end FP
end FeasibleLowerBounds
