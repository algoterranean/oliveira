module
public import FeasibleLowerBounds.Evaluate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-! The fixed-size clique verifier, including the link to the finite graph definition. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace Encoding


def tuples (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 =>
    let l := tuples n k
    (List.range n).flatMap (fun i => l.map (i :: ·))

theorem tuples_spec {n k : ℕ} {xs : List ℕ} :
    xs ∈ tuples n k ↔ xs.length = k ∧ ∀ i ∈ xs, i < n := by
  induction k generalizing xs with
  | zero => simp [tuples]; grind
  | succ k ih =>
    cases xs with
    | nil => simp [tuples]
    | cons i xs =>
      simp [tuples,List.mem_flatMap,ih]
      grind

def together (n : ℕ) (g : Word) (xs : List ℕ) :=
  xs.all fun i => xs.all fun j => decide (i = j) || bit n g i j

def hasClique (k n : ℕ) (g : Word) :=
  (tuples n k).any fun xs => decide (xs.dedup.length = k) && together n g xs

theorem clique_iff {n k : ℕ} {g : Word} {G : Graph}
    (h : Matches n g G) : hasClique k n g = true ↔ Clique n k G := by
  simp only [hasClique,List.any_eq_true,tuples_spec,Bool.and_eq_true,
    decide_eq_true_eq,together,List.all_eq_true,Bool.or_eq_true]
  constructor
  · rintro ⟨xs,⟨_,hs⟩,hc,he⟩
    refine ⟨xs.toFinset,fun _ hi => mem_range.mpr (hs _ (List.mem_toFinset.mp hi)),
      (List.card_toFinset xs).trans hc,?_⟩
    intro i hi j hj hne
    have h₁ := List.mem_toFinset.mp hi
    have h₂ := List.mem_toFinset.mp hj
    exact (h _ (hs _ h₁) _ (hs _ h₂)).mp ((he i h₁ j h₂).resolve_left hne)
  · rintro ⟨K,hs,hc,he⟩
    refine ⟨ordered K,⟨(ordered_length K).trans hc,
      fun _ hi => mem_range.mp (hs (ordered_mem.mp hi))⟩,?_,?_⟩
    · rw [← List.card_toFinset,ordered,sort_toFinset,hc]
    · intro i hi j hj
      have h₁ := ordered_mem.mp hi
      have h₂ := ordered_mem.mp hj
      exact or_iff_not_imp_left.mpr fun hne =>
        (h _ (mem_range.mp (hs h₁)) _ (mem_range.mp (hs h₂))).mpr (he _ h₁ _ h₂ hne)

theorem tuplesFP (k : ℕ) :
    ComputableInPolyTime (fun n => tuples n k) encUnary (encList (encList encUnary)) := by
  induction k with
  | zero => exact .const [[]]
  | succ k ih =>
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have hs := ih.comp hn
    refine (ComputableInPolyTime.unary_range' .id').flatMapWithInput
      (f := fun n i => (tuples n k).map (i :: ·)) ?_
    apply hs.mapWithInput (f := fun p l => p.2 :: l)
    exact (ComputableInPolyTime.cons encUnary).comp
      (((ComputableInPolyTime.fst (encProd encUnary encUnary) (encList encUnary)).snd').prod
        (.snd _ _))

theorem togetherFP : ComputableInPolyTime
    (fun p : (ℕ × Word) × List ℕ => together p.1.1 p.1.2 p.2)
    (encProd (encProd encUnary encBits) (encList encUnary)) encBool := by
  have hs := ComputableInPolyTime.snd (encProd encUnary encBits) (encList encUnary)
  apply hs.allWithInput (test := fun p i =>
    p.2.all fun j => decide (i = j) || bit p.1.1 p.1.2 i j)
  have h := ComputableInPolyTime.fst
    (encProd (encProd encUnary encBits) (encList encUnary)) encUnary
  apply h.snd'.allWithInput (test := fun p j =>
    decide (p.2 = j) || bit p.1.1.1 p.1.1.2 p.2 j)
  have ha := ComputableInPolyTime.fst
    (encProd (encProd (encProd encUnary encBits) (encList encUnary)) encUnary) encUnary
  have hj := ComputableInPolyTime.snd
    (encProd (encProd (encProd encUnary encBits) (encList encUnary)) encUnary) encUnary
  have hi := ha.snd'
  have hn := ha.fst'.fst'.fst'
  have hv := ha.fst'.fst'.snd'
  have hb := hv.bitsGetDWithInput (ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (hi.prod hn)).prod hj)) false
  polytime [bit]

theorem cliqueFP (k : ℕ) : ComputableInPolyTime
    (fun p : ℕ × Word => hasClique k p.1 p.2) (encProd encUnary encBits) encBool := by
  have h := (tuplesFP k).comp (.fst encUnary encBits)
  apply h.anyWithInput (test := fun p xs =>
    decide (xs.dedup.length = k) && together p.1 p.2 xs)
  have hs := ComputableInPolyTime.snd (encProd encUnary encBits) (encList encUnary)
  have hc := (ComputableInPolyTime.length encUnary).comp hs.dedup
  have ht := togetherFP
  polytime

end Encoding
end FeasibleLowerBounds
