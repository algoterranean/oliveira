module
public import FeasibleLowerBounds.Missing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/-! Exact binary score arithmetic and the polynomial-time color table. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


open CliqueColoring
abbrev xsEnc := encList encUnary
abbrev wordEnc := encList argsEnc
abbrev reqEnc := encList wordEnc
abbrev batchEnc := encList reqEnc
abbrev Query := List ℕ × ℕ × ℕ
abbrev queryEnc := encProd xsEnc argsEnc

def trial (p : Query) := extend (readColors p.1) p.2.1 p.2.2

theorem trialFP : ComputableInPolyTime (fun p : Query × ℕ => trial p.1 p.2)
    (encProd queryEnc encUnary) encUnary := by
  have h := ComputableInPolyTime.fst queryEnc encUnary
  have hn := ComputableInPolyTime.snd queryEnc encUnary
  have hs := h.fst'.listGetDWithInput hn 0
  have hi := h.snd'.fst'
  have hc := h.snd'.snd'
  simp only [trial,extend,readColors,← List.getD_eq_getElem?_getD]
  polytime

theorem digitFP (r : ℕ) : ComputableInPolyTime
    (fun p : Query × Lit => digit r (p.1.2.1+1) (trial p.1) p.2)
    (encProd queryEnc argsEnc) encNat := by
  have h := ComputableInPolyTime.fst queryEnc argsEnc
  have hx := ComputableInPolyTime.snd queryEnc argsEnc
  have hi := h.snd'.fst'
  have hj := hx.fst'
  have hc := hx.snd'
  have ht := trialFP.comp (h.prod hj)
  have hh : ComputableInPolyTime
      (fun p : Query × Lit => digit r (p.1.2.1+1) (trial p.1) p.2)
      (encProd queryEnc argsEnc) encUnary := by polytime [digit]
  exact ComputableInPolyTime.unary_to_binary.comp hh

theorem times_prod {α : Type} (f : α → ℕ) (l : List α) :
    times f l = (l.map f).prod := by
  induction l <;> simp_all [times]

theorem missFP (r : ℕ) : ComputableInPolyTime
    (fun p : Query × Word => miss r r (p.1.2.1+1) (trial p.1) p.2)
    (encProd queryEnc wordEnc) encNat := by
  have hw := ComputableInPolyTime.snd queryEnc wordEnc
  have hd := hw.mapWithInput (f := fun p x => digit r (p.1.2.1+1) (trial p.1) x)
    ((digitFP r).comp ((ComputableInPolyTime.fst _ _).fst'.prod (.snd _ _)))
  have he := ComputableInPolyTime.unary_sub.comp
    ((ComputableInPolyTime.const r).prod hw.length_list')
  have hp := (ComputableInPolyTime.const r (encOut := encNat)).binary_pow' he
  simp only [miss,gain,times_prod]
  exact ComputableInPolyTime.binary_sub.comp ((ComputableInPolyTime.const (r^r)).prod
    (ComputableInPolyTime.binary_mul.comp (hp.prod (ComputableInPolyTime.binary_prod.comp hd))))

theorem costFP (r : ℕ) : ComputableInPolyTime
    (fun p : Query × Request => cost r r (p.1.2.1+1) (trial p.1) p.2)
    (encProd queryEnc reqEnc) encNat := by
  have hd := ComputableInPolyTime.snd queryEnc reqEnc
  have hm := hd.mapWithInput (f := fun p w => miss r r (p.1.2.1+1) (trial p.1) w)
    ((missFP r).comp ((ComputableInPolyTime.fst _ _).fst'.prod (.snd _ _)))
  simp only [cost,times_prod]
  exact ComputableInPolyTime.binary_prod.comp hm

theorem scoreFP (r : ℕ) : ComputableInPolyTime
    (fun p : Query × List Request => score r r (p.1.2.1+1) (trial p.1) p.2)
    (encProd queryEnc batchEnc) encNat := by
  have hd := ComputableInPolyTime.snd queryEnc batchEnc
  have hc := hd.mapWithInput (f := fun p d => cost r r (p.1.2.1+1) (trial p.1) d)
    ((costFP r).comp ((ComputableInPolyTime.fst _ _).fst'.prod (.snd _ _)))
  exact ComputableInPolyTime.binary_sum.comp hc

variable {γ : Type} {enc : γ ↪ Wd}

theorem bestFP {f : γ → ℕ → ℕ}
    (h : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2)
      (encProd enc encUnary) encNat) (j : ℕ) :
    ComputableInPolyTime (fun p => best (f p) j) enc encUnary := by
  induction j with
  | zero => exact .const 0
  | succ j ih =>
    have hc := h.comp ((ComputableInPolyTime.id' (encIn := enc)).prod (.const j))
    have hi := h.comp ((ComputableInPolyTime.id' (encIn := enc)).prod ih)
    have ht := ComputableInPolyTime.binary_lt.comp (hc.prod hi)
    simpa only [best,Function.comp_def,decide_eq_true_eq] using ht.ite (.const j) ih

def next (r : ℕ) (ds : List Request) (xs : List ℕ) (i : ℕ) :=
  xs ++ [best (fun c => score r r (i+1) (extend (readColors xs) i c) ds) r]

theorem nextFP (r : ℕ) : ComputableInPolyTime
    (fun p : (List Request × List ℕ) × ℕ => next r p.1.1 p.1.2 p.2)
    (encProd (encProd batchEnc xsEnc) encUnary) xsEnc := by
  have hp := ComputableInPolyTime.fst (encProd (encProd batchEnc xsEnc) encUnary) encUnary
  have hs := (scoreFP r).comp
    ((hp.fst'.snd'.prod (hp.snd'.prod (.snd _ _))).prod hp.fst'.fst')
  have hb := bestFP (f := fun (p : (List Request × List ℕ) × ℕ) c => score r r (p.2+1)
    (extend (readColors p.1.2) p.2 c) p.1.1) hs r
  exact (ComputableInPolyTime.listAppend encUnary).comp
    ((ComputableInPolyTime.fst _ _).snd'.prod
      ((ComputableInPolyTime.cons encUnary).comp (hb.prod (.const []))))

theorem nextLength (r : ℕ) (ds : List Request) (xs : List ℕ) (i : ℕ) :
    (xsEnc (next r ds xs i)).length ≤ (xsEnc xs).length + (2*r+1) := by
  have hb (f : ℕ → ℕ) : best f r ≤ r := by
    cases r with
    | zero => simp [best]
    | succ r => exact (best_lt f (Nat.succ_pos _)).le
  simp only [next,xsEnc,Turing.MultiTapeTM.length_encList,List.map_append,List.map_cons,
    List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero,encUnary_apply,
    List.length_replicate]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hb _)) _) _

theorem colorsFP (r : ℕ) {n : γ → ℕ} {ds : γ → List Request}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime ds enc batchEnc) :
    ComputableInPolyTime (fun x => colors r r (ds x) (n x)) enc xsEnc := by
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth
    (step := next r) (encA := encUnary) hd hn.unary_range' (.const []) (nextFP r)
    (PolyBounded.const (2*r+1)) (fun x xs i _ => nextLength r (ds x) xs i)
  apply h.of_enc_eq
  intro x
  congr 1
  generalize n x = i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,List.foldl_append,← ih]
    rfl

end FP
end FeasibleLowerBounds
