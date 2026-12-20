module
public import FeasibleLowerBounds.OliveiraOrdinary

/-! Translate newest-first binary gate numbers into the chronological order of a board. The translation keeps all shared gates and the exact gate count. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Ordinary
open FeasibleLowerBounds.TermTime (Std std_lt)
open FeasibleLowerBounds.TermTime.Bridge (mask mask_le member)
open Finset
open scoped Classical
noncomputable section
variable {n s : ℕ}

namespace Chrono
variable {t : ℕ}
def renum (h : t ≤ s) (i : Fin t) := Fin.castLE h i.rev
def wire (h : t ≤ s) : Pin n t → Pin n s
  | .zero => .zero
  | .one => .one
  | .edge i j e => .edge i j e
  | .gate i => .gate (renum h i)

theorem before (h : t ≤ s) (x : Pin n t) : earlier t (wire h x) := by
  cases x with
  | gate i =>
    simp [earlier,refers,wire,renum]
    exact Nat.zero_lt_of_lt i.isLt
  | _ => simp [earlier,refers,wire]

theorem value (h : t ≤ s) (x : Pin n t) (g : FeasibleLowerBounds.Graph)
    (v : Fin s → Prop) (w : Fin t → Prop) (e : ∀ i, v (renum h i) ↔ w i) :
    FeasibleLowerBounds.Wire.value g v (wire h x) ↔ FeasibleLowerBounds.Wire.value g w x := by
  cases x with
  | gate i => exact e i
  | _ => rfl

structure Line (n s : ℕ) where
  op : FeasibleLowerBounds.Op
  x : Pin n s
  y : Pin n s

def list : {t : ℕ} → FeasibleLowerBounds.Net n t → t ≤ s → ℕ → Line n s
  | _,.empty,_,_ => ⟨.join,.zero,.zero⟩
  | t+1,.push c op x y,h,r =>
    let e := Nat.le_of_succ_le h
    if r = t then ⟨op,wire e x,wire e y⟩ else list c e r

theorem legal (c : FeasibleLowerBounds.Net n t) (h : t ≤ s) (r : ℕ) (hr : r < t) :
    earlier r (list c h r).x ∧ earlier r (list c h r).y := by
  induction c with
  | empty => omega
  | @push t c op x y ih =>
    by_cases e : r = t
    · subst r
      rw [list,ite_eq_left rfl]
      exact ⟨before _ _,before _ _⟩
    rw [list,ite_eq_right e]
    exact ih _ (by omega)

def Line.run (L : Line n s) (g : FeasibleLowerBounds.Graph) (v : Fin s → Prop) :=
  L.op.eval (FeasibleLowerBounds.Wire.value g v L.x) (FeasibleLowerBounds.Wire.value g v L.y)

theorem read (c : FeasibleLowerBounds.Net n t) (h : t ≤ s) (g : FeasibleLowerBounds.Graph) (v : Fin s → Prop)
    (hv : ∀ i : Fin s, i.val < t → (v i ↔ (list c h i.val).run g v)) :
    ∀ j, v (renum h j) ↔ c.values g j := by
  induction c with
  | empty => exact fun j => Fin.elim0 j
  | @push t c op x y ih =>
    have e := Nat.le_of_succ_le h
    have he := ih e (by
      intro i hi
      simpa only [list,ite_eq_right (Nat.ne_of_lt hi)] using hv i (by omega))
    intro j
    cases j using Fin.cases with
    | zero =>
      have hn : (renum h 0).val = t := by simp [renum]
      have eq := hv (renum h 0) (by omega)
      rw [hn,list,ite_eq_left rfl] at eq
      rw [eq,FeasibleLowerBounds.Net.values,Fin.cons_zero]
      change op.eval _ _ ↔ _
      rw [value e x g v _ he,value e y g v _ he]
    | succ j =>
      have hn : renum h j.succ = renum e j := by
        ext
        simp [renum,Fin.rev_succ]
      rw [hn,FeasibleLowerBounds.Net.values,Fin.cons_succ]
      exact he j

end Chrono

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
