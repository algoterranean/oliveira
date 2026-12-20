module
public import FeasibleLowerBounds.OliveiraPort

/-! Assign an address to each possible input of an ordinary finite gate. The unused addresses carry its neutral constant. Empty fan-in and shared wires need no exceptions. -/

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

def slots (n s : ℕ) := n*n+s+2

def address : Pin n s → ℕ
  | .zero => 0
  | .one => 1
  | .edge i j _ => i.val*n+j.val+2
  | .gate i => n*n+i.val+2

theorem pair_lt (i j : Fin n) : i.val*n+j.val < n*n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  omega

theorem pair_inj {i j k l : Fin n} (e : i.val*n+j.val = k.val*n+l.val) :
    i = k ∧ j = l := by
  have h := congrArg (· % n) e
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt l.isLt] at h
  have hl := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) (show i.val*n = k.val*n by omega)
  exact ⟨Fin.ext hl,Fin.ext h⟩

theorem below (p : Pin n s) : address p < slots n s := by
  cases p with
  | edge i j _ => have := pair_lt i j; simp only [slots,address]; omega
  | _ => simp only [slots,address]; omega

theorem inject : Function.Injective (address (n := n) (s := s)) := by
  intro x y e
  cases x <;> cases y <;> simp only [address] at e
  all_goals try first | rfl | omega
  · rename_i i j _ k l _
    obtain ⟨rfl,rfl⟩ := pair_inj (i := i) (j := j) (k := k) (l := l) (by omega)
    rfl
  · rename_i i j _ _
    have := pair_lt i j
    omega
  · rename_i _ i j _
    have := pair_lt i j
    omega
  rename_i i j
  exact congrArg FeasibleLowerBounds.Wire.gate (Fin.ext (show i.val = j.val by omega))

structure Row (n s : ℕ) where
  all : Bool
  fanin : Finset (Pin n s)

namespace Row
variable (R : Row n s)
def legal (r : ℕ) := ∀ p ∈ R.fanin, earlier r p
def neutral : Pin n s := if R.all then .one else .zero
def select (j : ℕ) : Pin n s :=
  if h : ∃ p ∈ R.fanin, address p = j then Classical.choose h else R.neutral

theorem reaches {p : Pin n s} (hp : p ∈ R.fanin) : R.select (address p) = p := by
  have h : ∃ q ∈ R.fanin, address q = address p := ⟨p,hp,rfl⟩
  rw [select,dite_eq_left h]
  exact inject (Classical.choose_spec h).2

theorem casesOnSlot (j : ℕ) : R.select j ∈ R.fanin ∨ R.select j = R.neutral := by
  unfold select
  split
  · rename_i h; exact Or.inl (Classical.choose_spec h).1
  exact Or.inr rfl

theorem legal_select {r : ℕ} (h : R.legal r) (j : ℕ) : earlier r (R.select j) := by
  rcases R.casesOnSlot j with e|e
  · exact h _ e
  rw [e,neutral]; split <;> simp [earlier,refers]

def eval (g : FeasibleLowerBounds.Graph) (v : Fin s → Prop) :=
  if R.all then ∀ p ∈ R.fanin, FeasibleLowerBounds.Wire.value g v p
  else ∃ p ∈ R.fanin, FeasibleLowerBounds.Wire.value g v p

theorem select_iff (g : FeasibleLowerBounds.Graph) (v : Fin s → Prop) :
    (if R.all then ∀ j < slots n s+1, FeasibleLowerBounds.Wire.value g v (R.select j)
      else ∃ j < slots n s+1, FeasibleLowerBounds.Wire.value g v (R.select j)) ↔ R.eval g v := by
  unfold eval
  cases ha : R.all <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · rintro ⟨j,_,he⟩
      rcases R.casesOnSlot j with e|e
      · exact ⟨_,e,he⟩
      simp [e,neutral,ha,FeasibleLowerBounds.Wire.value] at he
    rintro ⟨p,hp,h⟩
    exact ⟨address p,Nat.lt_succ_of_lt (below p),by rw [reaches R hp]; exact h⟩
  constructor
  · intro h p hp
    simpa only [reaches R hp] using h (address p) (Nat.lt_succ_of_lt (below p))
  intro h j _
  rcases R.casesOnSlot j with e|e
  · exact h _ e
  simp [e,neutral,ha,FeasibleLowerBounds.Wire.value]

end Row

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
