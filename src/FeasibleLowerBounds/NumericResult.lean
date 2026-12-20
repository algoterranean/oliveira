module
public import FeasibleLowerBounds.WordCompiler

/-! From numeric interpretations to the word laws. The only induction scheme in the interpretation concerns the value one of a compiled numeric term. -/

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

theorem marked (x : R) : M.ops.tag (mark B x) := by
  change mark B (mark B x) = mark B x
  exact Induction.mark_eq M.induction (Induction.len_mark M.induction x)

theorem tag_eq {x y : R} (hx : M.ops.tag x) (hy : M.ops.tag y) :
    x = y ↔ B.len x = B.len y :=
  ⟨congrArg _,fun h => Eq.trans (Eq.symm hx) ((Induction.mark_eq M.induction h).trans hy)⟩

theorem tag_lt {x y : R} (hx : M.ops.tag x) (hy : M.ops.tag y) :
    M.ops.lt x y ↔ B.len x < B.len y := by
  change (B.len x ≤ B.len y ∧ x ≠ y) ↔ _
  rw [lt_iff_le_and_ne,ne_eq,ne_eq,M.tag_eq hx hy]

theorem laws : Laws M.ops := by
  have I : Induction B := M.induction
  refine {
    marked := M.marked
    empty := B.mark_zero
    unit := B.mark_one
    plus := fun {x y} _ _ => I.mark_plus x y
    times := fun {x y} _ _ => I.mark_times x y
    prior := ?_
    drop_zero := B.half_zero
    grow := fun {x} _ => (I.next_step x).1
    undo := fun {x} h => (I.next_step x).2.trans h
    restore := fun h hn => (I.restore hn).trans h
    add_zero := ?_
    add_next := ?_
    mul_zero := ?_
    mul_next := ?_
    antisymm := fun hx hy h e => (M.tag_eq hx hy).mpr (le_antisymm h e)
    inflation := ?_
    bottom := ?_
    total := fun {x y} _ _ => le_total (B.len x) (B.len y)
    before := ?_
    below := ?_
    top := ?_
    ext := ?_
    clip_bit := ?_
    clip_eq := ?_
    put_bit := ?_
    base := ?_
    step := ?_
    notation_ind := ?_ }
  · intro x hx
    exact (I.mark_half x).symm.trans (congrArg (half B) hx)
  · intro x hx
    change plus B x 0 = x
    rw [plus,B.scale_zero,mul_one]
    exact hx
  · intro x y _ _
    apply (M.tag_eq (I.mark_plus x (next B y)) (I.mark_plus (plus B x y) 1)).mpr
    change B.len (plus B x (next B y)) = B.len (next B (plus B x y))
    rw [I.len_plus,I.len_next,I.len_next,I.len_plus,add_assoc]
  · intro x _
    change times B x 0 = 0
    rw [times,I.right_zero,tsub_self]
  · intro x y _ _
    apply (M.tag_eq (I.mark_times x (next B y)) (I.mark_plus (times B x y) x)).mpr
    rw [I.len_times,I.len_next,I.len_plus,I.len_times,mul_add_one]
  · intro x y _ _
    change B.len x ≤ B.len (plus B x y)
    rw [I.len_plus]
    exact le_self_add
  · intro x _
    exact B.empty.le.trans (zero_le : 0 ≤ B.len x)
  · intro x y hx _
    rw [M.tag_lt hx (show M.ops.tag (M.ops.next y) from I.mark_plus y 1)]
    change B.len x ≤ B.len y ↔ B.len x < B.len (next B y)
    rw [I.len_next,B.discrete]
  · intro x i hi h
    apply (M.tag_lt hi (M.marked x)).mpr
    rw [I.len_mark]
    exact I.below h
  · intro x i _ he
    apply I.top
    exact (I.len_mark x).symm.trans ((congrArg B.len (Eq.symm he)).trans (I.len_next i))
  · intro x y he hb
    apply I.ext ((I.len_mark x).symm.trans ((congrArg B.len he).trans (I.len_mark y)))
    intro i hi
    have H := hb (mark B i) (M.marked i)
      ((M.tag_lt (M.marked i) (M.marked x)).mpr (by rwa [I.len_mark,I.len_mark]))
    change (bit B x (mark B i) ↔ bit B y (mark B i)) at H
    unfold bit at H
    rw [I.len_mark] at H
    exact H
  · intro b i hb hi x
    rw [M.tag_lt hi hb]
    exact I.clip_bit b x i
  · intro b x _ h
    exact I.clip_eq ((I.len_mark x).ge.trans h)
  · intro i j hi hj x p
    rw [M.tag_lt hj hi,M.tag_eq hj hi]
    exact I.put_bit i x j p
  · intro n g h t v
    exact (M.init (value g) (value h) (value t) v).trans (M.value_spec g v)
  · intro n g h t x v hx
    have H := M.update (value g) (value h) (value t) x v hx
    dsimp only at H
    rw [M.value_spec t,M.value_spec h] at H
    exact H
  · intro n p v hb hs x
    exact (M.test_spec p _).mp (M.pind (test p) v ((M.test_spec p _).mpr hb)
      (fun i hi ih => (M.test_spec p _).mpr (hs i hi ((M.test_spec p _).mp ih))) x)

/-- One numerical test, with nine independent inputs. -/
theorem main {q : ℕ} (hq : 2 ≤ q) (v : Vec R 9) : M.run (test (claim q)) v = 1 :=
  (M.test_spec _ _).mpr (Word.main hq M.ops M.laws v)

/-- The threshold is fixed before the carrier, its arithmetic operations, its
interpretation of bounded recursion and the nine input values are chosen. -/
theorem powers (ℓ : ℕ) :
    ∃ N : ℕ, ∀ {S : Type} [CommSemiring S] [LinearOrder S] [IsStrictOrderedRing S]
      [CanonicallyOrderedAdd S] [_root_.Sub S] [OrderedSub S]
      {D : Base S} (A : Interpretation D) (v : Vec S 9),
      A.run (test (fixed ℓ N)) v = 1 := by
  obtain ⟨N,h⟩ := Word.powers ℓ
  refine ⟨N,?_⟩
  intro S _ _ _ _ _ _ D A v
  exact (A.test_spec _ _).mpr (h A.ops A.laws v)

theorem error (w : (Erase.model M.laws).Num) (J : Board (Erase.model M.laws))
    {q : ℕ} (hq : 2 ≤ q)
    (hw : (Erase.model M.laws).le (Small.num (Erase.model M.laws) (Estimate.threshold q)) w)
    (hv : J.valid w) (hs : Estimate.small (Erase.model M.laws) w J.D.H q) :
    J.error w (q+1) (M.run (value (selector q))
      (Erase.pack M.ops (Inputs.supply (Erase.model M.laws) w J))) := by
  rw [M.value_spec]
  exact Word.circuit_error M.ops M.laws w J hq hw hv hs

end Interpretation

end Digits

end Word

end Internal
end FeasibleLowerBounds
