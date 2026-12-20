module
public import FeasibleLowerBounds.ExactScores
public import Mathlib.Data.Nat.Choose.Bounds

/-! §3.3. Avoid all listed partial block assignments with an integer score. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

open CliqueColoring
namespace Blocks

def Valid (b t : ℕ) (w : Word) := w.length = t ∧ goodWord b t b w

def mass (b i : ℕ) (a : Coloring) (ds : List Word) :=
  (ds.map (times (digit b i a))).sum

def paint (b : ℕ) (ds : List Word) : ℕ → Coloring
  | 0 => fun _ => 0
  | i+1 =>
    let a := paint b ds i
    extend a i (best (fun c => mass b (i+1) (extend a i c) ds) b)

variable {b t : ℕ} {ds : List Word}

theorem average (i : ℕ) (a : Coloring) (hd : ∀ d ∈ ds, Valid b t d) :
    total (fun c => mass b (i+1) (extend a i c) ds) b = b * mass b i a ds := by
  induction ds with
  | nil => simp [mass,total_const]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hd
    have hw := hd.1.2
    have h := times_average b (fun x : Lit => x.1 = i) (digit b i a)
      (fun c => digit b (i+1) (extend a i c)) d
      (hw.2.2.imp fun h e f => h (e.trans f.symm))
      (fun x hx => digit_average b i a (hw.2.1 x hx).2)
      (fun _ _ h c => digit_fixed b i c a h)
    have e := ih hd.2
    unfold mass at e ⊢
    simp only [List.map_cons,List.sum_cons,total_add,h,e,Nat.mul_add]

theorem safe (hb : 0 < b) (hd : ∀ d ∈ ds, Valid b t d) (hs : ds.length < b^t) :
    (∀ i, paint b ds b i < b) ∧ ∀ d ∈ ds, ¬ realizes (paint b ds b) d := by
  have inv (j : ℕ) :
      (∀ i, paint b ds j i < b) ∧ mass b j (paint b ds j) ds ≤ ds.length := by
    induction j with
    | zero =>
      refine ⟨fun _ => hb,?_⟩
      change mass b 0 (fun _ => 0) ds ≤ ds.length
      clear hd hs
      induction ds with
      | nil => simp [mass]
      | cons d l ih =>
        have hh : times (digit b 0 (fun _ => 0)) d = 1^d.length :=
          times_const (fun x _ => by simp [digit])
        simp only [mass,List.map_cons,List.sum_cons,List.length_cons,hh,one_pow] at *
        omega
    | succ i ih =>
      constructor
      · intro j
        simp only [paint,extend]
        split
        · exact best_lt _ hb
        · exact ih.1 _
      · exact (best_score _ hb (average i _ hd)).trans ih.2
  refine ⟨(inv b).1, fun d hm h => ?_⟩
  have e : times (digit b b (paint b ds b)) d = b^t := by
    rw [times_const (b := b) (fun x hx => by
      simp [digit,(hd d hm).2.2.1 x hx |>.1,h x hx]),(hd d hm).1]
  have hle (l : List Word) (hl : d ∈ l) :
      times (digit b b (paint b ds b)) d ≤ mass b b (paint b ds b) l := by
    induction l with
    | nil => simp at hl
    | cons x l ih =>
      simp only [mass,List.map_cons,List.sum_cons] at *
      rcases List.mem_cons.mp hl with rfl | hg
      · omega
      · exact (ih hg).trans (Nat.le_add_left _ _)
  exact hs.not_ge (e ▸ (hle ds hm).trans (inv b).2)

end Blocks

end FeasibleLowerBounds.Parity
