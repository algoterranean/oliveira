module
public import FeasibleLowerBounds.TermSearch

/-! The limited-recursion evaluator is a bounded-growth polynomial-time fold. The cap is monotone in the index and does not read the accumulator. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

def Number (t : LFPNumTerm Γ) := ∀ {α : Type} {e : α ↪ List Bool} {ρ : α → Data Γ},
  Feasible e ρ → Small e (fun x => t.eval interp (ρ x))

def StringTerm (t : LFPStrTerm Γ) := ∀ {α : Type} {e : α ↪ List Bool} {ρ : α → Data Γ},
  Feasible e ρ → Word e (fun x => t.eval interp (ρ x))

def Formula (p : OpenFormula Γ) := ∀ {α : Type} {e : α ↪ List Bool} {ρ : α → Data Γ},
  Feasible e ρ → Test e (fun x => p.Realize interp (ρ x))

def Tuple (ts : TermEnv Γ Δ) := ∀ {α : Type} {e : α ↪ List Bool} {ρ : α → Data Γ},
  Feasible e ρ → Feasible e (fun x => ts.eval interp (ρ x))

variable {ρ : α → Data Γ}
theorem least (h : Feasible enc ρ) (t : L2NumTerm Γ) (p : OpenFormula (.num :: Γ))
    (hp : Formula p) : Small enc (fun x => Std.minNumVal t p (ρ x)) := by
  apply search (fun x i => p.Realize interp (ScopedEnv.cons i (ρ x))) (h.l2 t)
    (hp ((h.comp (fst enc encUnary)).consN (snd enc encUnary)))
  · exact fun x => Std.minNum_le t p (ρ x)
  · exact fun x h => Std.minNum_sat t p _ ((std_lt ..).mpr h)
  exact fun x i hi => Std.minNum_minimal t p _ _ ((std_lt ..).mpr hi)

theorem comprehension (h : Feasible enc ρ) (t : L2NumTerm Γ) (p : OpenFormula (.num :: Γ))
    (hp : Formula p) : Word enc (fun x => Std.compStrVal t p (ρ x)) := by
  apply tabulate (fun x i => p.Realize interp (ScopedEnv.cons i (ρ x))) (h.l2 t)
    (hp ((h.comp (fst enc encUnary)).consN (snd enc encUnary)))
  exact fun x i => (Std.compStr_bit t p (ρ x) i).trans (and_congr (std_lt ..) Iff.rfl)

variable (G : LFPStrTerm Γ) (H : LFPStrTerm (.num :: .str :: Γ)) (t : L2NumTerm (.num :: Γ))

def update (r : Data Γ) (v i : ℕ) : ℕ :=
  Nat.mod (H.eval interp (ScopedEnv.cons i (ScopedEnv.cons v r)))
    (Nat.pow 2 (t.eval interp (ScopedEnv.cons i r)))

theorem unfold_rec (r : Data Γ) (n : ℕ) :
    Std.limRecVal G H t n r = (List.range n).foldl (update H t r) (G.eval interp r) := by
  induction n with
  | zero => exact Std.limRec_zero G H t r
  | succ n ih =>
    erw [List.range_succ,List.foldl_append,← ih,List.foldl_cons,List.foldl_nil]
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    apply (Std.limRec_succ G H t n r i).trans
    erw [update,Nat.testBit_mod_two_pow]
    exact (and_congr (std_lt ..) Iff.rfl).trans (by simp; intro; rfl)

theorem recursion (h : Feasible enc ρ) {n : α → ℕ} (hn : Small enc n)
    (hg : StringTerm G) (hh : StringTerm H) : Word enc (fun x => Std.limRecVal G H t (n x) (ρ x)) := by
  let bound : α → ℕ := fun x => (t.eval interp (ScopedEnv.cons (n x) (ρ x)) : ℕ)
  have hb : Small enc bound := (h.consN hn).l2 t
  have hp : PolyBounded (fun x => (enc x).length) bound := by
    have hlen (x : ℕ) : (encUnary x).length = x := by simp [encUnary_apply]
    simpa only [hlen] using hb.polyBounded_length
  have hid : ComputableInPolyTime (fun x => x) enc enc := .of_eq (fun _ => rfl)
  simp only [unfold_rec]
  apply foldlWith_of_bounded_growth (encA := encUnary) (step := fun x => update H t (ρ x))
    hid hn.unary_range' (hg h) _ hp
  · intro x v i hi
    rw [Turing.MultiTapeTM.encNat_apply,Nat.size_eq_bits_len]
    apply Nat.le_add_left_of_le
    exact Nat.le_trans (Nat.size_le.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
      (mono t (ρ x) (List.mem_range.mp hi).le)
  have l := fst (encProd enc encNat) encUnary
  have i := snd (encProd enc encNat) encUnary
  have a := h.comp l.fst'
  exact binary_mod_two_pow (hh ((a.consS l.snd').consN i)) ((a.consN i).l2 t)

end
end FeasibleLowerBounds.TermTime
