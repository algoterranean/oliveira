module
public import FeasibleLowerBounds.OliveiraSound

/-! Standard semantics for arbitrary finite fan-in monotone circuits, including direct output wires, shared subcircuits, and empty gates. -/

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

namespace DAG
variable (C : DAG n s)

def Evaluates (g : FeasibleLowerBounds.Graph) (v : Fin s → Prop) :=
  ∀ i, v i ↔ (C.row i).eval g v

def Accepts (g : FeasibleLowerBounds.Graph) := ∃ v, C.Evaluates g v ∧ FeasibleLowerBounds.Wire.value g v C.out

theorem final (g : FeasibleLowerBounds.Graph) (v : Fin s → Prop) :
    (C.levels s).eval g v ↔ FeasibleLowerBounds.Wire.value g v C.out := by
  simp [levels,Row.eval]

theorem read_gate {G T : ℕ} (hg : Graph.simple Std n G) (ht : C.pack.evaluates n G T) :
    C.Evaluates (adj n G) (fun i => Std.bit T i.val) ∧
    (Std.bit T s ↔ FeasibleLowerBounds.Wire.value (adj n G) (fun i => Std.bit T i.val) C.out) := by
  have eqn (r : ℕ) (hr : r < s+1) :=
    (ht r ((std_lt ..).mpr hr)).trans (C.level_value hg (Std.bit T) hr)
  refine ⟨fun i => ?_,(eqn s (by omega)).trans (C.final _ _)⟩
  simpa only [levels,dite_eq_left i.isLt,Fin.eta] using eqn i.val (by omega)

theorem eval_unique {g : FeasibleLowerBounds.Graph} {v w : Fin s → Prop}
    (hv : C.Evaluates g v) (hw : C.Evaluates g w) : v = w := by
  funext i
  apply propext
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he (p : Pin n s) (hp : p ∈ (C.row i).fanin) :
        FeasibleLowerBounds.Wire.value g v p ↔ FeasibleLowerBounds.Wire.value g w p := by
      cases p with
      | gate j => exact ih j (C.ordered i _ hp _ ⟨j,rfl,rfl⟩)
      | _ => rfl
    rw [hv i,hw i]
    unfold Row.eval
    split
    · exact forall_congr' fun p => imp_congr_right (he p)
    exact exists_congr fun p => and_congr_right (he p)

theorem total {g : FeasibleLowerBounds.Graph} (hg : Simple n g) : ∃! v, C.Evaluates g v := by
  obtain ⟨hs,he⟩ := encode hg
  have h := (C.read_gate hs (Wide.evaluated C.pack n _)).1
  rw [he] at h
  exact ⟨_,h,fun _ hv => C.eval_unique hv h⟩

theorem accepts_iff {G : ℕ} (hg : Graph.simple Std n G) :
    Wide.accepts C.pack n G ↔ C.Accepts (adj n G) := by
  constructor
  · rintro ⟨T,hT,h⟩
    obtain ⟨hv,ho⟩ := C.read_gate hg hT
    exact ⟨_,hv,ho.mp h⟩
  rintro ⟨v,hv,ho⟩
  have ht := Wide.evaluated C.pack n G
  obtain ⟨hw,he⟩ := C.read_gate hg ht
  rw [C.eval_unique hv hw] at ho
  exact ⟨_,ht,he.mpr ho⟩

theorem counterexample {ℓ k N : ℕ} (h : Bound (Wide.sentence ℓ k N))
    (hn : N ≤ n) (hs : s ≤ n^ℓ) :
    ∃ g, Simple n g ∧ ¬(C.Accepts g ↔ FeasibleLowerBounds.Clique n k g) := by
  have hm := (Wide.no_circuit Std ℓ k N).mp (meaning h)
  have he := hm n (by erw [TermTime.Bridge.literal]; exact hn) C.pack (C.admissible hs)
  unfold Wide.Computes at he
  simp only [not_forall,exists_prop] at he
  obtain ⟨G,hg,he⟩ := he
  exact ⟨adj n G,simple hg,fun h => he ((C.accepts_iff hg).trans (h.trans (clique n G k).symm))⟩

end DAG

end
end Ordinary

end FeasibleLowerBounds.Internal.Oliveira
