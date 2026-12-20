module
public import FeasibleLowerBounds.JerabekTheory
public import FeasibleLowerBounds.RefuterProof

/-!
Translate parameterized arithmetic predicates to genuine basic-language formulas. Every
parameter is a variable in the finite context. No constants for nonstandard elements are added
to L.
-/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {m n k : ℕ}

variable {M : Type} [L.Structure M]

scoped instance zeroInst {M : Type} [L.Structure M] : Zero M := ⟨zero M⟩
scoped instance addInst {M : Type} [L.Structure M] : Add M := ⟨plus⟩
scoped instance mulInst {M : Type} [L.Structure M] : Mul M := ⟨times⟩
scoped instance leInst {M : Type} [L.Structure M] : LE M := ⟨LEval⟩

def Covers (v : Vec M n) (l : List M) := ∀ x ∈ l, ∃ i, v i = x

omit [L.Structure M] in
theorem Covers.left {v : Vec M n} {a b : List M} (h : Covers v (a ++ b)) : Covers v a :=
  fun x hx => h x (List.mem_append_left _ hx)

omit [L.Structure M] in
theorem Covers.right {v : Vec M n} {a b : List M} (h : Covers v (a ++ b)) : Covers v b :=
  fun x hx => h x (List.mem_append_right _ hx)

theorem quoteTerm {f : M → M} (hf : Polynomial succ f) :
    ∃ l : List M, ∀ {n} (v : Vec M n), Covers v l → ∃ t : Body (n+1),
      t.Arithmetic ∧ ∀ x, t.eval (push x v) = f x := by
  induction hf with
  | arg => exact ⟨[],fun _ _ => ⟨.var 0,.var _,fun _ => rfl⟩⟩
  | param c =>
    refine ⟨[c],?_⟩
    intro n v h
    obtain ⟨i,hi⟩ := h c (by simp)
    exact ⟨.var i.succ,.var _,fun x => by simp [Body.eval,push,hi]⟩
  | succ _ ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨l,?_⟩
    intro n v hv
    obtain ⟨t,ht,e⟩ := h v hv
    refine ⟨t.succ,.base ?_,fun x => by rw [Body.at_succ,e]⟩
    intro i
    fin_cases i
    exact ht
  | add _ _ i j =>
    obtain ⟨l,h⟩ := i
    obtain ⟨k,g⟩ := j
    refine ⟨l ++ k,?_⟩
    intro n v hv
    obtain ⟨s,hs,e⟩ := h v hv.left
    obtain ⟨t,ht,d⟩ := g v hv.right
    refine ⟨s.plus t,.base ?_,fun x => by rw [Body.at_plus,e,d]; rfl⟩
    intro a
    fin_cases a
    · exact hs
    · exact ht
  | mul _ _ i j =>
    obtain ⟨l,h⟩ := i
    obtain ⟨k,g⟩ := j
    refine ⟨l ++ k,?_⟩
    intro n v hv
    obtain ⟨s,hs,e⟩ := h v hv.left
    obtain ⟨t,ht,d⟩ := g v hv.right
    refine ⟨s.times t,.base ?_,fun x => by rw [Body.at_times,e,d]; rfl⟩
    intro a
    fin_cases a
    · exact hs
    · exact ht

theorem quoteFormula {p : M → Prop} (hp : Open succ p) :
    ∃ l : List M, ∀ {n} (v : Vec M n), Covers v l → ∃ q : Pred (n+1),
      q.OpenBasic ∧ ∀ x, q.holds (push x v) ↔ p x := by
  induction hp with
  | eq a b =>
    obtain ⟨l,h⟩ := quoteTerm a
    obtain ⟨k,g⟩ := quoteTerm b
    refine ⟨l ++ k,?_⟩
    intro n v hv
    obtain ⟨s,hs,e⟩ := h v hv.left
    obtain ⟨t,ht,d⟩ := g v hv.right
    exact ⟨.eq s t,⟨.eq hs ht,.eq _ _⟩,fun x => by rw [Pred.holds,e,d]⟩
  | le a b =>
    obtain ⟨l,h⟩ := quoteTerm a
    obtain ⟨k,g⟩ := quoteTerm b
    refine ⟨l ++ k,?_⟩
    intro n v hv
    obtain ⟨s,hs,e⟩ := h v hv.left
    obtain ⟨t,ht,d⟩ := g v hv.right
    exact ⟨.le s t,⟨.le hs ht,.le _ _⟩,fun x => by rw [Pred.holds,e,d]; rfl⟩
  | disj _ _ a b =>
    obtain ⟨l,h⟩ := a
    obtain ⟨k,g⟩ := b
    refine ⟨l ++ k,?_⟩
    intro n v hv
    obtain ⟨s,hs,e⟩ := h v hv.left
    obtain ⟨t,ht,d⟩ := g v hv.right
    exact ⟨s.disj t,⟨.imp (.imp hs.1 .bot) ht.1,.imp (.imp hs.2 .bot) ht.2⟩,fun x =>
      (Pred.disj_iff _ _ _).trans (or_congr (e x) (d x))⟩
  | imp _ _ a b =>
    obtain ⟨l,h⟩ := a
    obtain ⟨k,g⟩ := b
    refine ⟨l ++ k,?_⟩
    intro n v hv
    obtain ⟨s,hs,e⟩ := h v hv.left
    obtain ⟨t,ht,d⟩ := g v hv.right
    exact ⟨.imp s t,⟨.imp hs.1 ht.1,.imp hs.2 ht.2⟩,fun x => imp_congr (e x) (d x)⟩

theorem elementary_ind [M ⊨ Fragment] {p : M → Prop} (hp : Open succ p)
    (hb : p 0) (hs : ∀ x, p x → p (succ x)) (x : M) : p x := by
  obtain ⟨l,h⟩ := quoteFormula hp
  obtain ⟨q,hq,e⟩ := h l.get (fun _ hx => List.mem_iff_get.mp hx)
  exact (e x).mp (ind hq l.get ((e _).mpr hb)
    (fun a ha => (e _).mpr (hs a ((e _).mp ha))) x)

end FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek
