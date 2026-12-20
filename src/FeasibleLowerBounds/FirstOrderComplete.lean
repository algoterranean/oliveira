module
public import FeasibleLowerBounds.FirstOrderSound

/-!
Completeness by the quotient of ground terms. Propositional compactness makes the result a
finite inductive derivation.
-/

@[expose] public section

namespace FeasibleLowerBounds.FirstOrderProof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
variable {n k : ℕ}

variable {Λ : Language.{0,0}} {T : Λ.Theory}

structure Diagram (T : Λ.Theory) where
  v : Atom Λ → Prop
  law : ∀ {p}, Rule T p → holds v p

namespace Diagram
noncomputable section
variable (D : Diagram T)

def setoid : Setoid (Ground Λ) where
  r x y := D.v (.eq x y)
  iseqv := ⟨fun x => D.law (.refl x), fun {x y} h => D.law (.symm x y) h,
    fun {x y z} h g => D.law (.trans x y z) h g⟩

abbrev Carrier := Quotient D.setoid

def q (x : Ground Λ) : D.Carrier := Quotient.mk D.setoid x

theorem eq (x y : Ground Λ) : D.v (.eq x y) ↔ D.q x = D.q y :=
  ⟨fun h => Quotient.sound (s := D.setoid) h, fun h => Quotient.exact h⟩

theorem out (x : D.Carrier) : D.q x.out = x := Quotient.out_eq _

instance : Nonempty D.Carrier := ⟨D.q .seed⟩

instance str : Λ.Structure D.Carrier where
  funMap f v := D.q (.app f fun i => (v i).out)
  RelMap r v := D.v (.rel r fun i => (v i).out)

def args (v : Env Λ n) : Fin n → D.Carrier := fun i => D.q (v i)

theorem same_of {v w : Env Λ n} (h : ∀ i, D.q (v i) = D.q (w i)) : holds D.v (same v w) := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    rw [same,holds]
    exact ⟨(D.eq _ _).mpr (h 0), ih (fun i => h i.succ)⟩

theorem map_app (f : Λ.Functions n) (v : Env Λ n) :
    D.q (.app f v) = funMap f (D.args v) := by
  exact (D.eq _ _).mp (D.law (.func f v (fun i => (D.q (v i)).out))
    (D.same_of fun i => (D.out (D.q (v i))).symm))

theorem map_rel (r : Λ.Relations n) (v : Env Λ n) :
    D.v (.rel r v) ↔ RelMap r (D.args v) := by
  let w := fun i => (D.q (v i)).out
  exact ⟨D.law (.rel r v w) (D.same_of fun i => (D.out (D.q (v i))).symm),
    D.law (.rel r w v) (D.same_of fun i => D.out (D.q (v i)))⟩

theorem snoc (v : Env Λ n) (a : Ground Λ) :
    D.args (extend v a) = Fin.snoc (D.args v) (D.q a) := by
  funext i
  cases i using Fin.lastCases <;> simp [extend,args]

theorem sub (v : Env Λ n) (t : Λ.Term (Empty ⊕ Fin n)) :
    D.q (substitute v t) = t.realize (Sum.elim default (D.args v)) := by
  match t with
  | .var (.inl e) => exact e.elim
  | .var (.inr _) => rfl
  | .func f t =>
    exact (D.map_app f _).trans (congrArg (funMap f) (funext fun i => sub v (t i)))

theorem truth {n : ℕ} (v : Env Λ n) (p : Form Λ n) :
    holds D.v (instantiate v p) ↔ p.Realize default (D.args v) := by
  match p with
  | .falsum => rfl
  | .equal a b =>
    refine (D.eq (substitute v a) (substitute v b)).trans ?_
    rw [D.sub,D.sub]
    rfl
  | .rel r t =>
    exact (D.map_rel r _).trans (iff_of_eq (congrArg (RelMap r) (funext fun i => D.sub v (t i))))
  | .imp p q => exact imp_congr (truth v p) (truth v q)
  | .all p =>
    constructor
    · intro h x
      have hx := (truth (extend v x.out) p).mp (D.law (.elim p v x.out) h)
      rw [D.snoc,D.out] at hx
      exact hx
    · intro h
      apply D.law (.witness p v)
      apply (truth _ p).mpr
      rw [D.snoc]
      exact h _

theorem closed (p : Λ.Sentence) : holds D.v (sentence p) ↔ D.Carrier ⊨ p := by
  rw [sentence,D.truth]
  change _ ↔ FirstOrder.Language.Formula.Realize p (default : Empty → D.Carrier)
  unfold FirstOrder.Language.Formula.Realize
  rw [show D.args (Fin.elim0 : Env Λ 0) = default from Subsingleton.elim _ _]

instance model : D.Carrier ⊨ T :=
  T.model_iff.mpr fun p hp => (D.closed p).mp (D.law (.theory hp))

end
end Diagram

theorem complete {p : Λ.Sentence} (h : T ⊨ᵇ p) : Proves T p := by
  apply compact
  intro v hv
  let D : Diagram T := ⟨v,fun {_} hp => hv _ hp⟩
  exact (D.closed p).mpr (h.realize_sentence D.Carrier)

theorem proof_iff {p : Λ.Sentence} : Proves T p ↔ T ⊨ᵇ p :=
  ⟨sound,complete⟩

end FeasibleLowerBounds.FirstOrderProof
