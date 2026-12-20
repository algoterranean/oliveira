module
public import FeasibleLowerBounds.Greedy

/-! Polynomial-time folds with a checked growth allowance. Bounds on actual terms and log entries. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


variable {α β γ π : Type} {input : γ ↪ Wd} {items : α ↪ Wd} {state : β ↪ Wd}
  {param : π ↪ Wd}

def guardStep (e : β ↪ Wd) (allowance : π → ℕ) (step : π → β → α → β)
    (p : π) (b : β) (a : α) :=
  let c := step p b a
  if (e c).length ≤ (e b).length + allowance p then c else b

theorem guardedFold {ps : γ → π} {xs : γ → List α} {init : γ → β}
    (step : π → β → α → β) (allowance : π → ℕ)
    (hp : ComputableInPolyTime ps input param)
    (hl : ComputableInPolyTime xs input (encList items))
    (hi : ComputableInPolyTime init input state)
    (hs : ComputableInPolyTime (fun p : (π × β) × α => step p.1.1 p.1.2 p.2)
      (encProd (encProd param state) items) state)
    (ha : ComputableInPolyTime allowance param encUnary) :
    ComputableInPolyTime (fun x => (xs x).foldl (guardStep state allowance step (ps x))
      (init x)) input state := by
  have hb := ComputableInPolyTime.fst (encProd param state) items
  have hn := ComputableInPolyTime.encoding_length state
  have hle := ComputableInPolyTime.unary_le.comp ((hn.comp hs).prod
    (ComputableInPolyTime.unary_add.comp ((hn.comp hb.snd').prod (ha.comp hb.fst'))))
  have hh : PolyBounded (fun x => (input x).length) (fun x => allowance (ps x)) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using
      (ha.comp hp).polyBounded_length
  apply ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := items) (step := guardStep state allowance step) hp hl hi _ hh
  · intros
    simp only [guardStep]
    split <;> omega
  · simpa only [guardStep,Function.comp_def,decide_eq_true_eq] using hle.ite hs hb.snd'

def vsize (n r : ℕ) := r * (2*n+1)
def fsize (n r count : ℕ) := count * (2*vsize n r+1)

theorem vlength {S : VSet} {n r : ℕ} (h : S ⊆ range n) (hr : S.card ≤ r) :
    (vEnc S).length ≤ vsize n r := by
  change (encList encUnary (ordered S)).length ≤ _
  exact length_encList_unary_le (by rwa [ordered_length]) fun _ hi =>
    (mem_range.mp (h (ordered_mem.mp hi))).le

theorem flength {F : Family} {n r count : ℕ}
    (h : ∀ S ∈ F, S ⊆ range n ∧ S.card ≤ r) (hc : F.card ≤ count) :
    (fEnc F).length ≤ fsize n r count := by
  change (encList vEnc (rows F)).length ≤ _
  apply length_encList_le_mul vEnc (by rwa [rows,length_sort])
  intro S hs
  exact vlength (h S (mem_rows.mp hs)).1 (h S (mem_rows.mp hs)).2

def fields : Flower ↪ VSet × Family × ℕ :=
  ⟨fun f => (f.core,f.rows,f.h),by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    simpa using h⟩

abbrev flowerEnc := fields.trans (encProd vEnc (encProd fEnc encUnary))
abbrev logEnc := encList flowerEnc

def entrySize (n r P : ℕ) := 2*vsize n r+1+(2*fsize n r P+1+r)

theorem flowerLength {f : Flower} {n r P : ℕ} (h : Legal n r P f) (hp : 2 ≤ P) :
    (flowerEnc f).length ≤ entrySize n r P := by
  obtain ⟨hb,_,hc,hs,_⟩ := h
  have hne : f.rows.Nonempty := card_pos.mp (by omega)
  obtain ⟨S,hm⟩ := hne
  have hu := vlength ((hs S hm).1.trans (hs S hm).2.1) (show f.core.card ≤ r by omega)
  have hd : (fEnc f.rows).length ≤ fsize n r P := by
    apply flength _ hc.le
    intro T ht
    obtain ⟨hs,hn,he⟩ := hs T ht
    rw [card_sdiff_of_subset hs] at he
    exact ⟨hn,by omega⟩
  change (encProd vEnc (encProd fEnc encUnary) (f.core,f.rows,f.h)).length ≤ _
  simp only [length_encProd,encUnary_apply,List.length_replicate,entrySize]
  omega

theorem logLength {l : List Flower} {n r P N : ℕ} (hp : 2 ≤ P)
    (h : ∀ f ∈ l, Legal n r P f) (hl : l.length ≤ N) :
    (logEnc l).length ≤ N*(2*entrySize n r P+1) :=
  length_encList_le_mul _ hl fun f hf => flowerLength (h f hf) hp

end FP
end FeasibleLowerBounds
