module
public import FeasibleLowerBounds.Growth

/-! A polynomial-time implementation of the complete reduction, including the ordered flower log. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


abbrev argsEnc := encProd encUnary encUnary
abbrev redEnc := encProd fEnc logEnc
abbrev State := Family × List Flower

variable {γ : Type} {e : γ ↪ Wd} {n r P : ℕ} {F : Family}

theorem normFP : ComputableInPolyTime norm vEnc vEnc := by
  have h := cardFP vertices (.id' (encIn := vEnc))
  polytime [norm]

theorem bundleFP {ff : γ → Family} {p t : γ → ℕ} {u : γ → VSet}
    (hf : ComputableInPolyTime ff e fEnc) (hp : ComputableInPolyTime p e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hu : ComputableInPolyTime u e vEnc) :
    ComputableInPolyTime (fun x => bundle (ff x) (p x) (t x) (u x)) e flowerEnc := by
  have hs := greedyFP (linkFP hf ht hu) hu hp
  apply (hu.prod (hs.prod (ComputableInPolyTime.unary_sub.comp
      (ht.prod (cardFP vertices hu))))).of_enc_eq
  intro
  rfl

theorem replaceFP {ff : γ → Family} {g : γ → Flower}
    (hf : ComputableInPolyTime ff e fEnc) (hg : ComputableInPolyTime g e flowerEnc) :
    ComputableInPolyTime (fun x => replace (ff x) (g x)) e fEnc := by
  have h : ComputableInPolyTime fields flowerEnc (encProd vEnc (encProd fEnc encUnary)) :=
    .of_eq (fun _ => rfl)
  have hm := h.comp hg
  exact insertFP families (normFP.comp hm.fst') (sdiffFP families hf hm.snd'.fst')

def applyKey (P : ℕ) (s : State) (x : ℕ × VSet) : State :=
  let f := bundle s.1 P x.1 x.2
  (replace s.1 f, s.2 ++ [f])

def attempt (r : ℕ) (p : ℕ × ℕ) (s : State) (_ : ℕ) :=
  let key := pick r (r*p.2) s.1
  if key.isSome then applyKey p.2 s (key.getD (0,∅)) else s

def growth (r : ℕ) (p : ℕ × ℕ) :=
  2*(2*vsize p.1 r+1)+(2*entrySize p.1 r p.2+1)

def tick (r : ℕ) := guardStep redEnc (growth r) (attempt r)

def compressAll (r n P : ℕ) (F : Family) :=
  (List.range F.card).foldl (tick r (n,P)) (F,[])

theorem attemptFP (r : ℕ) : ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × State) × ℕ => attempt r p.1.1 p.1.2 p.2)
    (encProd (encProd argsEnc redEnc) encUnary) redEnc := by
  have h := ComputableInPolyTime.fst (encProd argsEnc redEnc) encUnary
  have hp := h.fst'.snd'
  have hf := h.snd'.fst'
  have hk := (pickFP r).comp
    ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const r).prod hp)).prod hf)
  have hx := hk.optionGetDWithInput (.const (0,∅))
  have hb := bundleFP hf hp hx.fst' hx.snd'
  have hl := (ComputableInPolyTime.listAppend flowerEnc).comp (h.snd'.snd'.prod
    ((ComputableInPolyTime.cons flowerEnc).comp (hb.prod (.const []))))
  exact hk.optionIsSome.ite ((replaceFP hf hb).prod hl) h.snd'

theorem compressFP (r : ℕ) {nn pp : γ → ℕ} {ff : γ → Family}
    (hn : ComputableInPolyTime nn e encUnary) (hp : ComputableInPolyTime pp e encUnary)
    (hf : ComputableInPolyTime ff e fEnc) :
    ComputableInPolyTime (fun x => compressAll r (nn x) (pp x) (ff x)) e redEnc := by
  exact guardedFold (attempt r) (growth r) (hn.prod hp) (cardFP families hf).unary_range'
    (hf.prod (.const [])) (attemptFP r) (by polytime [growth,entrySize,fsize,vsize])


theorem tick_eq {t : ℕ} {U : VSet} (hr : 2 ≤ r) (hp : 2 ≤ P) (hf : Bounded n r F)
    (l : List Flower) (i : ℕ) (hw : worst (r*P) F = some (t,U)) :
    tick r (n,P) (F,l) i = applyKey P (F,l) (t,U) := by
  have h := (bundle_spec (by omega) hf hw).1
  let f := bundle F P t U
  have hrow : (vEnc (norm U)).length ≤ vsize n r := by
    obtain ⟨S,hm⟩ := card_pos.mp (show 0 < f.rows.card from h.2.2.1.symm ▸
      (show 0 < P by omega))
    have hu : U ⊆ range n := (h.2.2.2.1 S hm).1.trans (h.2.2.2.1 S hm).2.1
    exact (setMono vertices (norm_sub U)).trans
      (vlength hu (Nat.le_of_add_right_le h.1))
  have hrep : (fEnc (replace F f)).length ≤ (fEnc F).length + (2*vsize n r+1) :=
    (insertLength families _ _).trans (Nat.add_le_add
      (setMono families sdiff_subset) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hrow) 1))
  have hlog : (logEnc (l ++ [f])).length ≤ (logEnc l).length + (2*entrySize n r P+1) := by
    simp only [logEnc,Turing.MultiTapeTM.length_encList,List.map_append,List.map_cons,
      List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (flowerLength h hp)) 1) _
  have ha : attempt r (n,P) (F,l) i = applyKey P (F,l) (t,U) := by
    simp [attempt,pick_eq _ hf,hw]
  simp only [tick,guardStep,ha]
  apply ite_eq_left
  change (redEnc (replace F f,l ++ [f])).length ≤ _
  simp only [redEnc,length_encProd,growth]
  omega

theorem tick_none (hf : Bounded n r F) (l : List Flower) (i : ℕ)
    (hw : worst (r*P) F = none) : tick r (n,P) (F,l) i = (F,l) := by
  simp [tick,guardStep,attempt,pick_eq _ hf,hw]

theorem fold_none (hf : Bounded n r F) (l : List Flower)
    (hw : worst (r*P) F = none) (xs : List ℕ) :
    xs.foldl (tick r (n,P)) (F,l) = (F,l) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.foldl_cons,tick_none hf l i hw,ih]

theorem fold_eq (hr : 2 ≤ r) (hp : 2 ≤ P) (xs : List ℕ)
    (hf : Bounded n r F) (l : List Flower) (hle : F.card ≤ xs.length) :
    let d := scan hr hp xs.length F hf hle
    xs.foldl (tick r (n,P)) (F,l) = (d.family,l ++ d.log) := by
  induction xs generalizing l F with
  | nil => simp [scan]
  | cons i xs ih =>
    simp only [List.length_cons,scan,advance]
    split
    · next hw => simp [fold_none hf l hw]
    · next t U hw =>
      have hm := bundle_spec (show 0 < r by omega) hf hw
      have hs := replace_smaller hp hm.1 hm.2
      simp only [List.foldl_cons,tick_eq hr hp hf l i hw,applyKey]
      simp only [List.length_cons] at hle
      rw [ih (replace_bounded hp hm.1 hf) _ (by omega)]
      simp

theorem compress_eq (hr : 2 ≤ r) (hp : 2 ≤ P) (hf : Bounded n r F) :
    compressAll r n P F = ((reduce hr hp hf).family,(reduce hr hp hf).log) := by
  simpa only [List.length_range,List.nil_append,reduce,compressAll] using
    fold_eq hr hp (List.range F.card) hf [] (by simp)

end FP
end FeasibleLowerBounds
