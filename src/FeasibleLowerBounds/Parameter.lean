module
public import FeasibleLowerBounds.NumericCode

/-! Translating arithmetic induction predicates. Parameter lists are concatenated when two previously compiled expressions are combined. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Digits
set_option linter.unusedSectionVars false
variable {R : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [_root_.Sub R] [OrderedSub R]
variable {B : Base R} (M : Interpretation B)


namespace Interpretation
open Classical

theorem equal (x y : Code n) (v : Vec R n) :
    M.run (.equal x y) v = if M.run x v = M.run y v then 1 else 0 := by
  simp only [Code.equal,M.branch,M.one,M.zero]
  simp only [← ite_and, ← le_antisymm_iff]

theorem choose (p x y : Code n) (v : Vec R n) :
    M.run (.choose p x y) v = if M.run p v = 1 then M.run x v else M.run y v := by
  simp only [Code.choose,M.branch,M.one]
  simp only [← ite_and, ← le_antisymm_iff]

def Represents (f : R → R) : Prop :=
  ∃ n, ∃ c : Code (n+1), ∃ ρ : Vec R n, ∀ x, M.run c (push x ρ) = f x

variable {M}
theorem Represents.pair {f g : R → R} (hf : M.Represents f) (hg : M.Represents g) :
    ∃ n, ∃ a b : Code (n+1), ∃ ρ : Vec R n,
    (∀ x, M.run a (push x ρ) = f x) ∧ ∀ x, M.run b (push x ρ) = g x := by
  obtain ⟨n,a,ρ,ha⟩ := hf
  obtain ⟨m,b,σ,hb⟩ := hg
  let l : Fin (n+1) → Code (n+m+1) := push (.arg 0) (fun i => .arg (i.castAdd m).succ)
  let r : Fin (m+1) → Code (n+m+1) := push (.arg 0) (fun i => .arg (i.natAdd n).succ)
  refine ⟨n+m,.comp a l,.comp b r,Fin.append ρ σ,?_,?_⟩
  · intro x
    rw [M.comp,← ha x]
    apply congrArg (M.run a)
    funext i
    cases i using Fin.cases <;> simp [l,push,M.arg]
  · intro x
    rw [M.comp,← hb x]
    apply congrArg (M.run b)
    funext i
    cases i using Fin.cases <;> simp [r,push,M.arg]

variable (M)
theorem basic {f : R → R} (h : Basic B f) : M.Represents f := by
  induction h with
  | arg => exact ⟨0,.arg 0,Fin.elim0,fun x => by simp [M.arg,push]⟩
  | param a => exact ⟨1,.arg (Fin.succ 0),fun _ => a,fun x => by simp [M.arg,push]⟩
  | pred _ ih =>
    obtain ⟨n,c,v,hc⟩ := ih
    exact ⟨n,.sub c .one,v,fun x => by rw [M.sub,hc,M.one]⟩
  | len _ ih =>
    obtain ⟨n,c,v,hc⟩ := ih
    exact ⟨n,.len c,v,fun x => by rw [M.len,hc]⟩
  | add _ _ i j =>
    obtain ⟨n,a,b,v,ha,hb⟩ := i.pair j
    exact ⟨n,.add a b,v,fun x => by rw [M.add,ha,hb]⟩
  | mul _ _ i j =>
    obtain ⟨n,a,b,v,ha,hb⟩ := i.pair j
    exact ⟨n,.mul a b,v,fun x => by rw [M.mul,ha,hb]⟩
  | shr _ _ i j =>
    obtain ⟨n,a,b,v,ha,hb⟩ := i.pair j
    exact ⟨n,.shr a b,v,fun x => by rw [M.shr,ha,hb]⟩
  | smash _ _ i j =>
    obtain ⟨n,a,b,v,ha,hb⟩ := i.pair j
    exact ⟨n,.smash a b,v,fun x => by rw [M.smash,ha,hb]⟩


theorem formula {p : R → Prop} (h : Formula B p) :
    M.Represents (fun x => if p x then 1 else 0) := by
  induction h with
  | eq f g =>
    obtain ⟨n,a,b,v,ha,hb⟩ := (M.basic f).pair (M.basic g)
    exact ⟨n,.equal a b,v,fun x => by rw [M.equal,ha,hb]; simp only; split_ifs <;> rfl⟩
  | le f g =>
    obtain ⟨n,a,b,v,ha,hb⟩ := (M.basic f).pair (M.basic g)
    exact ⟨n,.branch a b .one .zero,v,fun x => by rw [M.branch,ha,hb,M.one,M.zero]; simp only; split_ifs <;> rfl⟩
  | lt f g =>
    obtain ⟨n,a,b,v,ha,hb⟩ := (M.basic f).pair (M.basic g)
    refine ⟨n,.branch b a .zero .one,v,fun x => ?_⟩
    rw [M.branch,ha,hb,M.one,M.zero]
    simp only [← not_le,ite_not]
  | neg _ ih =>
    obtain ⟨n,a,v,ha⟩ := ih
    refine ⟨n,.choose a .zero .one,v,fun x => ?_⟩
    rw [M.choose,M.zero,M.one,ha]
    split_ifs <;> simp_all
  | @conj p q _ _ i j =>
    obtain ⟨n,a,b,v,ha,hb⟩ := i.pair j
    refine ⟨n,.choose a b .zero,v,fun x => ?_⟩
    rw [M.choose,M.zero,ha,hb]
    by_cases hp : p x <;> simp [hp]
  | @imp p q _ _ i j =>
    obtain ⟨n,a,b,v,ha,hb⟩ := i.pair j
    refine ⟨n,.choose a b .one,v,fun x => ?_⟩
    rw [M.choose,M.one,ha,hb]
    by_cases hp : p x <;> simp [hp]

include M in
/-- All the arithmetic inductions used in the word proofs reduce to the
single scheme for a numerical test returning one. -/
theorem induction : Induction B := by
  intro p hp h0 hs x
  obtain ⟨n,c,v,hc⟩ := M.formula hp
  have he (z) : M.run c (push z v) = 1 ↔ p z := by
    rw [hc]
    by_cases h : p z <;> simp [h]
  exact (he x).mp (M.pind c v ((he 0).mpr h0)
    (fun z hz ih => (he z).mpr (hs z hz ((he _).mp ih))) x)

end Interpretation

end Digits

end Word

end Internal
end FeasibleLowerBounds
