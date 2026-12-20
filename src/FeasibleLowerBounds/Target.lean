module
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import Mathlib.ModelTheory.Complexity
public import FeasibleLowerBounds.Clique

/-! The explicit first-order refutation condition on raw words. Complexity of the test is separate from constructing the graph. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace Encoding


open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

def eligible (k : ℕ) (z w : Word) :=
  decide (threshold (k-1) ≤ z.length) && mon (z,w) &&
    decide (constant (k-1) * count w * z.length.size^k < z.length^k)

def mismatch (k : ℕ) (z w g : Word) :=
  !(decide (val z.length w g = hasClique k z.length g))

theorem eligibleFP (k : ℕ) : ComputableInPolyTime (fun p : Word × Word => eligible k p.1 p.2)
    (encProd encBits encBits) encBool := by
  have hn := Decoder.unary.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)
  have hs := countFP.comp (ComputableInPolyTime.snd encBits encBits)
  have hl := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hn)
  have hm := monFP
  polytime [eligible]

theorem mismatchFP (k : ℕ) : ComputableInPolyTime
    (fun p : (Word × Word) × Word => mismatch k p.1.1 p.1.2 p.2)
    (encProd (encProd encBits encBits) encBits) encBool := by
  have h := ComputableInPolyTime.fst (encProd encBits encBits) encBits
  have hg := ComputableInPolyTime.snd (encProd encBits encBits) encBits
  have hp := (Decoder.unary.computableInPolyTime.comp h.fst').prod hg
  have hv := valFP.comp (hp.prod h.snd')
  have hc := (cliqueFP k).comp hp
  polytime [mismatch]

theorem word_theorem (k : ℕ) (hk : 3 ≤ k) (z w : Word) (h : eligible k z w = true) :
    mismatch k z w (output k hk z w) = true := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,mon_spec] at h
  obtain ⟨⟨hn,hm⟩,hs⟩ := h
  obtain ⟨⟨s,C⟩,he⟩ := Option.isSome_iff_exists.mp hm
  have hc : count w = s := count_spec he
  rw [hc] at hs
  have hm : Matches z.length (output k hk z w) (run k hk z w).graph :=
    matrix_matches _ _
  have hbad := (encoded_correct _ hk _ _ _ he hn hs).2
  rw [mismatch,Bool.not_eq_true',decide_eq_false_iff_not,Bool.eq_iff_iff,
    val_iff hm he,clique_iff hm]
  exact hbad

/-- A concrete signature for the formula. The graph selector is its sole
function symbol. The guard and graph-test symbols have arity two and three. -/
inductive Func : ℕ → Type
  | out : Func 2

inductive Rel : ℕ → Type
  | guard : Rel 2
  | test : Rel 3

abbrev Lang : Language where
  Functions := Func
  Relations := Rel

def outputSym : Lang.Functions 2 := .out
def hypSym : Lang.Relations 2 := .guard
def testSym : Lang.Relations 3 := .test

@[instance_reducible] def interpretation (k : ℕ) (hk : 3 ≤ k) : Lang.Structure Word where
  funMap := fun {i} h v => by
    cases h
    exact output k hk (v 0) (v 1)
  RelMap := fun {i} h v => by
    cases h with
    | guard => exact eligible k (v 0) (v 1) = true
    | test => exact mismatch k (v 0) (v 1) (v 2) = true

def target : Lang.Sentence :=
  let z : Lang.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let w : Lang.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  let g : Lang.Term (Empty ⊕ Fin 2) := .func outputSym ![z,w]
  .all (.all (hypSym.boundedFormula ![z,w] ⟹ testSym.boundedFormula ![z,w,g]))

theorem universal_target : target.IsUniversal :=
  .all (.all (.of_isQF (.imp (.of_isAtomic (.rel _ _)) (.of_isAtomic (.rel _ _)))))

theorem standard_target (k : ℕ) (hk : 3 ≤ k) :
    letI := interpretation k hk
    Word ⊨ target := by
  let _ := interpretation k hk
  simp only [target,Sentence.Realize,Formula.Realize,BoundedFormula.realize_all,
    BoundedFormula.realize_imp]
  exact word_theorem k hk

end Encoding
end FeasibleLowerBounds
