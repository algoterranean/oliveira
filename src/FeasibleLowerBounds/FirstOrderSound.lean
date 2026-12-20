module
public import FeasibleLowerBounds.FirstOrderProof

/-!
Soundness for all nonempty models. Counterexample names are a logical device interpreted by
classical choice. They impose no extra assumptions on the theory.
-/

@[expose] public section

namespace FeasibleLowerBounds.FirstOrderProof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
variable {n k : ℕ}

variable {Λ : Language.{0,0}} {T : Λ.Theory}

namespace Interpretation
noncomputable section
open Classical
variable (M : Type) [Λ.Structure M] [Nonempty M]

def pick (p : M → Prop) : M :=
  if h : ∃ x, ¬ p x then choose h else Classical.arbitrary M

theorem pick_spec {p : M → Prop} (h : p (pick M p)) : ∀ x, p x := by
  intro x
  by_contra hn
  have he : ∃ x, ¬p x := ⟨x,hn⟩
  rw [pick,dite_eq_left he] at h
  exact (choose_spec he) h

def val : Ground Λ → M
  | .seed => Classical.arbitrary M
  | .app f v => funMap f (fun i => val (v i))
  | .witness p v => pick M (fun x => p.Realize default (Fin.snoc (fun i => val (v i)) x))

def args (v : Env Λ n) : Fin n → M := fun i => val M (v i)

def truth : Atom Λ → Prop
  | .eq x y => val M x = val M y
  | .rel r v => RelMap r (args M v)
  | .all p v => ∀ x, p.Realize default (Fin.snoc (args M v) x)

theorem sub (v : Env Λ n) (t : Λ.Term (Empty ⊕ Fin n)) :
    val M (substitute v t) = t.realize (Sum.elim default (args M v)) := by
  match t with
  | .var (.inl e) => exact e.elim
  | .var (.inr _) => rfl
  | .func f t => exact congrArg (funMap f) (funext fun i => sub v (t i))

theorem instantiate_iff (v : Env Λ n) (p : Form Λ n) :
    holds (truth M) (instantiate v p) ↔ p.Realize default (args M v) := by
  match p with
  | .falsum | .all _ => rfl
  | .equal a b =>
    change val M (substitute v a) = val M (substitute v b) ↔ _
    rw [sub,sub]
    rfl
  | .rel r t =>
    exact iff_of_eq (congrArg (RelMap r) (funext fun i => sub M v (t i)))
  | .imp p q => exact imp_congr (instantiate_iff v p) (instantiate_iff v q)

theorem closed (p : Λ.Sentence) : holds (truth M) (sentence p) ↔ M ⊨ p := by
  rw [sentence,instantiate_iff]
  change _ ↔ FirstOrder.Language.Formula.Realize p (default : Empty → M)
  unfold FirstOrder.Language.Formula.Realize
  rw [show args M (Fin.elim0 : Env Λ 0) = default from Subsingleton.elim _ _]

theorem snoc (v : Env Λ n) (t : Ground Λ) :
    args M (extend v t) = Fin.snoc (args M v) (val M t) := by
  funext i
  cases i using Fin.lastCases <;> simp [extend,args]

theorem agree (v w : Env Λ n) (h : holds (truth M) (same v w)) : args M v = args M w := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [same,holds] at h
    funext i
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => exact congrFun (ih (fun j => v j.succ) (fun j => w j.succ) h.2) i

theorem rule [M ⊨ T] {p : Formula Λ} (h : Rule T p) : holds (truth M) p := by
  cases h with
  | theory h => exact (closed M _).mpr (T.realize_sentence_of_mem h)
  | refl _ => exact rfl
  | symm _ _ => exact fun h => Eq.symm h
  | trans _ _ _ => exact fun h g => Eq.trans h g
  | func f v w => exact fun h => congrArg (funMap f) (agree M v w h)
  | rel r v w => exact fun h => Eq.mp (congrArg (RelMap r) (agree M v w h))
  | elim p v a =>
    intro h
    rw [instantiate_iff,snoc]
    exact h (val M a)
  | witness p v =>
    intro h
    rw [instantiate_iff,snoc] at h
    exact pick_spec M (p := fun x => p.Realize default (Fin.snoc (args M v) x)) h

end
end Interpretation

theorem sound {p : Λ.Sentence} (d : Proves T p) : T ⊨ᵇ p := by
  apply Theory.models_sentence_iff.mpr
  intro A
  exact (Interpretation.closed A p).mp
    (d.sound (Interpretation.truth A) (fun _ h => Interpretation.rule A h))

end FeasibleLowerBounds.FirstOrderProof
