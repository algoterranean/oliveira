module
public import FeasibleLowerBounds.WideLayout

/-! Specifications for the three generated tables. Every arithmetic operation here is on the model's number sort. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Wide
open Link
variable {M : VPVModel.{0}}
variable (D : Circuit M)
local notation "H" => Circuit.height D
local notation "J" => expand D
local notation "E" => M.toLFPInterp
local notation "η" => data D

theorem size : (J).D.H = H := rfl
theorem legal (n : M.Num) : (J).valid n ↔ D.valid n := by
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  intro u _ _
  left
  apply Count.no_hits
  intro k hk he
  have hb := ((entry M _ _ _ _).mp he).2
  have hl := M.l1 _ _ hb
  change M.lt _ (M.len ((Partial.ones (Γ := Fields) .zero).eval E η)) at hl
  rw [Partial.length_ones,LFPNumTerm.eval] at hl
  exact ltZero M _ hl

theorem neutral (n : M.Num) (G : M.Str) (u : M.Num) :
    Simulation.clique M n G (Source.vertices M n (J).left u) := by
  intro k _ _ _ he
  have hb := ((entry M _ _ _ _).mp he).2
  have hl := M.l1 _ _ hb
  change M.lt _ (M.len ((Partial.ones (Γ := Fields) .zero).eval E η)) at hl
  rw [Partial.length_ones,LFPNumTerm.eval] at hl
  exact (ltZero M _ hl).elim

variable {r k : M.Num}
theorem tag_at (hr : M.lt r D.rows) (hk : M.lt k D.span) :
    M.bit (J).D.tag (D.pos r k) ↔ M.bit D.flags r := by
  change M.bit ((Mark.term height tag).eval E η) _ ↔ _
  erw [Mark.spec,Mark.bit,and_iff_right (D.pos_lt hr hk)]
  change M.bit D.flags (Digit.div M D.rows D.span (D.pos r k)) ↔ _
  rw [(D.decode hr hk).1]

theorem bank_at (p : OpenFormula Cell) (h : LFPNumTerm Fields) {u v : M.Num}
    (hu : M.lt u (h.eval E η)) (hv : M.lt v H) :
    M.bit (row M ((Tabulate.term (bank p) height h).eval E η) H u) v ↔
      p.Realize E (ScopedEnv.cons v (ScopedEnv.cons u η)) := by
  erw [Tabulate.term_spec,Tabulate.atRow _ _ _ _ _ hu]
  · rw [bank,Mark.spec,Mark.bit,(Weighted.Data.shift_matches M η u).evalN]
    exact and_iff_right hv
  rw [bank,Mark.spec,(Weighted.Data.shift_matches M η u).evalN]
  exact M.compStr_len_le _ _ _

theorem left_at {u v : M.Num} (hu : M.le u H) (hv : M.lt v u) :
    M.bit (row M (J).D.L H u) v ↔
      M.add v M.one = u ∧ (u = H ∨ Digit.rem M D.rows D.span u ≠ M.zero) :=
  bank_at D left (.add height .one) ((M.b11 _ _).mp hu) (ltLe M hv hu)

theorem right_at (hr : M.lt r D.rows) (hk : M.lt k D.span) {v : M.Num}
    (hv : M.lt v (D.pos r k)) :
    M.bit (row M (J).D.R H (D.pos r k)) v ↔
      M.lt (D.ref r k) r ∧ v = D.tail (D.ref r k) := by
  have ht := D.pos_lt hr hk
  apply (bank_at D right height ht (ltLe M hv ht.1)).trans
  let a := Digit.div M D.rows D.span (D.pos r k)
  let f := fun i => Count.first M (row M D.refs D.rows (D.pos r k)) i
  change M.le (M.add (f a) M.one) a ∧ v = D.tail (f a) ↔ _
  rw [show a = r from (D.decode hr hk).1,succ_le]
  rfl

end Wide

end FeasibleLowerBounds.Internal.Oliveira
