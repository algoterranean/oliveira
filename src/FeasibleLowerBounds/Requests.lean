module
public import FeasibleLowerBounds.Score

/-! Compilation of petal requests with a fixed bound on pattern length. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


variable {γ : Type} {enc : γ ↪ Wd} {n r p : ℕ}
  {fixed : γ → VSet} {count : γ → ℕ} {ff : γ → Flower}

def patternsUpTo (r : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | j+1, h =>
    if h = j+1 then CliqueColoring.patterns r (j+1) else patternsUpTo r j h

theorem patterns_eq (r j h : ℕ) (he : h ≤ j) :
    patternsUpTo r j h = CliqueColoring.patterns r h := by
  induction j with
  | zero =>
    obtain rfl : h = 0 := by omega
    rfl
  | succ j ih =>
    rw [patternsUpTo]
    split
    · subst h; rfl
    · exact ih (by omega)

theorem patternsFP (r j : ℕ) :
    ComputableInPolyTime (patternsUpTo r j) encUnary (encList xsEnc) := by
  induction j with
  | zero => exact .const [[]]
  | succ j ih =>
    have h : ComputableInPolyTime (fun h : ℕ => decide (h = j+1)) encUnary encBool :=
      by polytime
    simpa only [patternsUpTo,decide_eq_true_eq] using
      h.ite (.const (CliqueColoring.patterns r (j+1))) ih

theorem fieldFP (hf : ComputableInPolyTime ff enc flowerEnc) :
    ComputableInPolyTime (fun x => ((ff x).core,(ff x).rows,(ff x).h))
      enc (encProd vEnc (encProd fEnc encUnary)) :=
  hf.of_enc_eq fun _ => rfl

theorem reserveFP (hs : ComputableInPolyTime fixed enc vEnc)
    (hp : ComputableInPolyTime count enc encUnary)
    (hf : ComputableInPolyTime ff enc flowerEnc) :
    ComputableInPolyTime (fun x => reserve (fixed x) (count x) (ff x)) enc fEnc := by
  have hd := fieldFP hf
  have ha := filterFP families hd.snd'.fst'
    (fun x S => ¬ ¬ Disjoint (S \ (ff x).core) (fixed x))
    (by
      have h := disjointFP vertices
        (sdiffFP vertices (.snd enc vEnc) (hd.fst'.comp (.fst _ _))) (hs.comp (.fst _ _))
      simpa only [not_not,Function.comp_def] using! h)
  exact (setOf families).comp (((listOf families).comp ha).listTakeWithInput hp)

theorem petalsFP (hs : ComputableInPolyTime fixed enc vEnc)
    (hp : ComputableInPolyTime count enc encUnary)
    (hf : ComputableInPolyTime ff enc flowerEnc) :
    ComputableInPolyTime (fun x => (request (fixed x) (count x) (ff x)).petals)
      enc (encList xsEnc) := by
  have h := (listOf families).comp (reserveFP hs hp hf)
  exact h.mapWithInput (f := fun p S => ordered (S \ (ff p).core))
    ((listOf vertices).comp (sdiffFP vertices (.snd _ _) ((fieldFP hf).fst'.comp (.fst _ _))))

def expand (r : ℕ) (fixed : VSet) (p : ℕ) (f : Flower) :=
  (patternsUpTo r r f.h).map (CliqueColoring.request (request fixed p f))

theorem expandFP (r : ℕ) (hs : ComputableInPolyTime fixed enc vEnc)
    (hp : ComputableInPolyTime count enc encUnary)
    (hf : ComputableInPolyTime ff enc flowerEnc) :
    ComputableInPolyTime (fun x => expand r (fixed x) (count x) (ff x)) enc batchEnc := by
  have h := (patternsFP r r).comp (fieldFP hf).snd'.snd'
  apply h.mapWithInput (f := fun x => CliqueColoring.request (request (fixed x) (count x) (ff x)))
  apply ((petalsFP hs hp hf).comp (.fst _ xsEnc)).mapWithInput
    (f := fun p s => s.zip p.2)
  exact (ComputableInPolyTime.zip encUnary encUnary).comp
    ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.fst _ _).snd')

def batch (r : ℕ) (fixed : VSet) (p : ℕ) (log : List Flower) :=
  log.flatMap (expand r fixed p)

theorem batchFP (r : ℕ) {l : γ → List Flower}
    (hs : ComputableInPolyTime fixed enc vEnc) (hp : ComputableInPolyTime count enc encUnary)
    (hl : ComputableInPolyTime l enc logEnc) :
    ComputableInPolyTime (fun x => batch r (fixed x) (count x) (l x)) enc batchEnc :=
  hl.flatMapWithInput (f := fun x => expand r (fixed x) (count x))
    (expandFP r (hs.comp (.fst _ _)) (hp.comp (.fst _ _)) (.snd _ _))

theorem batch_eq {log : List Flower} (hl : ∀ f ∈ log, Legal n r (p+r) f) (S : VSet) :
    batch r S p log = CliqueColoring.compile r (log.map (request S p)) := by
  rw [batch,CliqueColoring.compile,List.flatMap_map]
  apply List.flatMap_congr
  intro f hf
  rw [expand,patterns_eq _ _ _ (Nat.le_of_add_left_le (hl f hf).1)]
  rfl


def colorAt (r n p : ℕ) (S : VSet) (log : List Flower) :=
  let xs := CliqueColoring.colors r r (batch r S p log) n
  CliqueColoring.override (ordered S) (fun v => (ordered S).idxOf v)
    (CliqueColoring.readColors xs)

theorem color_eq {log : List Flower} {u : ℕ} (hl : ∀ f ∈ log, Legal n r (r^r*u+r) f)
    (S : VSet) : colorAt r n (r^r*u) S log = assign n r u S log := by
  rw [colorAt,batch_eq hl]
  rfl

theorem colorFP (r : ℕ) {nn i : γ → ℕ} {l : γ → List Flower}
    (hn : ComputableInPolyTime nn enc encUnary) (hp : ComputableInPolyTime count enc encUnary)
    (hs : ComputableInPolyTime fixed enc vEnc) (hl : ComputableInPolyTime l enc logEnc)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => colorAt r (nn x) (count x) (fixed x) (l x) (i x))
      enc encUnary := by
  have hc := colorsFP r hn (batchFP r hs hp hl)
  have hh := hc.listGetDWithInput hi 0
  have hm := memFP vertices hi hs
  have ht := (ComputableInPolyTime.idxOf encUnary).comp (((listOf vertices).comp hs).prod hi)
  apply (hm.ite ht hh).of_enc_eq
  intro p
  simp only [colorAt,CliqueColoring.override,CliqueColoring.readColors,ordered_mem,
    decide_eq_true_eq,List.getD_eq_getElem?_getD,Function.comp_apply]
  rfl

end FP
end FeasibleLowerBounds
