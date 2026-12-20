module
public import FeasibleLowerBounds.OliveiraScan

/-! Restrict the prefix induction to wires of depth at most d. At those wires the signed network agrees with the full sequential scan even when other wires have unbounded depth. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Cone
open Link
open Weighted.Data (shift_matches)
open Ordered (wire every)
open _root_.FeasibleLowerBounds.Internal.Small (num)
variable (M : VPVModel.{0}) (η : Context M Ordered.Six)
local notation "D" => Ordered.matrix
local notation "E" => M.toLFPInterp
local notation "w" => Ordered.matrix.width.eval E η
local notation "g" => Ordered.matrix.gates.eval E η
local notation "b" => M.add w (num M 2)
local notation "s" => M.add b g
local notation "o" => Ordered.output.eval E η
local notation "T" => Ordered.matrix.edges.eval E η
local notation "K" => Ordered.matrix.neg.eval E η

theorem deeper (d : ℕ) : ∀ i, (D).depth M η d i → (D).depth M η (d+1) i := by
  induction d with
  | zero =>
    intro i h j hj e
    exact ⟨(h j hj e).1,fun hb => ((h j hj e).2 hb).elim⟩
  | succ d ih =>
    intro i h j hj e
    exact ⟨(h j hj e).1,fun hb k hk ek => ih k ((h j hj e).2 hb k hk ek)⟩

theorem child (d : ℕ) {i : M.Num} (hi : M.lt i s) (hb : M.le b i) (hn : ¬M.bit K i)
    (hd : (D).depth M η d i) : (D).below M η i ((D).depth M η d) := by
  cases d with
  | zero => exact (((D).at_source M η hi hn _).mp hd hb).elim
  | succ d =>
    exact fun j hj e => deeper M η d _ (((D).depth_logic M η hi hb hn d).mp hd j hj e)

theorem step_agrees (ho : (D).ordered M η) (d : ℕ) {z Y : M.Str}
    (hy : (D).evaluates M η z Y) {i : M.Num} (hi : M.lt i s) (hd : (D).depth M η d i)
    (ih : ∀ j, M.lt j i → (D).depth M η d j → ((D).eval M η (2*d+1) z j ↔ M.bit Y j)) :
    (D).eval M η (2*d+1) z i ↔ M.bit Y i := by
  by_cases hb : M.le b i
  · by_cases hn : M.bit K i
    · rw [Ordered.not_gate_at M D η d ho z hi hd hn,(hy i hi).2.1 hb hn]
      exact not_congr (ih _ ((ho i hi).1 hn).2.1 ((Ordered.depth_not M D η ho hi hn d).mp hd))
    rw [(hy i hi).2.2 hb hn]
    refine (Ordered.settle M D η z d i hi hd _ le_rfl).symm.trans
      ((Ordered.logic M D η _ _ hi hb hn).trans ?_)
    exact Ordered.gate_congr M D η fun j hj e =>
      ih j ((ho i hi).2 hb j hj e) (child M η d hi hb hn hd j hj e)
  exact (Ordered.input M D η _ _ hi hb).trans ((hy i hi).1 hb).symm

def mask (d : ℕ) (Y : LFPStrTerm AC.Seven) :=
  Mark.term AC.C.size (.and (AC.C.depthTest d) (.bit (Weighted.Data.shift.strT Y) wire))

theorem mask_iff (d : ℕ) (Y : LFPStrTerm AC.Seven) (z : M.Str) {i : M.Num} (hi : M.lt i s) :
    M.bit ((mask d Y).eval E (AC.env M η z)) i ↔
      (D).depth M η d i ∧ M.bit (Y.eval E (AC.env M η z)) i := by
  rw [mask,Mark.spec,Mark.bit,Ordered.size_spec,OpenFormula.Realize,Ordered.depth_iff,AC.depth,
    OpenFormula.Realize,(shift_matches M (AC.env M η z) i).evalS]
  exact and_iff_right hi

theorem extend (z : M.Str) (m : ℕ) :
    ∀ i, M.lt i s → (AC.C.eval M (AC.env M η z) m z i ↔ (D).eval M η m z i) := by
  induction m with
  | zero => exact fun _ _ => Iff.rfl
  | succ m ih =>
    intro i hi
    rw [Ordered.next M AC.C (AC.env M η z) _ _ hi,Ordered.next M D η _ _ hi]
    apply Network.toggle_congr
    exact exists_congr fun j => and_congr_right fun hj => and_congr Iff.rfl
      (Network.toggle_congr (ih j hj))

theorem quick (d : ℕ) (z : M.Str) {i : M.Num} (hi : M.lt i s) :
    M.bit ((AC.C.trace d AC.x).eval E (AC.env M η z)) i ↔ (D).eval M η (2*d+1) z i :=
  (Ordered.trace_iff M AC.C (AC.env M η z) d AC.x hi).trans (extend M η z _ _ hi)

theorem agrees (ho : (D).ordered M η) (d : ℕ) (z : M.Str) :
    ∀ i, M.lt i s → (D).depth M η d i →
      ((D).eval M η (2*d+1) z i ↔ M.bit (values M η z) i) := by
  let X := (mask d (AC.C.trace d AC.x)).eval E (AC.env M η z)
  let Y := (mask d full).eval E (AC.env M η z)
  have eq (i : M.Num) (hi : M.lt i s) : (M.bit X i ↔ M.bit Y i) ↔
      ((D).depth M η d i → ((D).eval M η (2*d+1) z i ↔ M.bit (values M η z) i)) := by
    unfold X Y values
    rw [mask_iff M η _ _ _ hi,mask_iff M η _ _ _ hi,quick M η _ _ hi]
    by_cases h : (D).depth M η d i <;> simp [h]
  suffices h : ∀ i, M.lt i s → (M.bit X i ↔ M.bit Y i) from
    fun i hi => (eq i hi).mp (h i hi)
  apply (Ordered.prefix_iff M X Y s).mp
  apply upto M Ordered.matchPrefix (ScopedEnv.cons X (Count.on M Y))
  · exact (Ordered.prefix_iff M X Y _).mpr (fun _ hi => (ltZero M _ hi).elim)
  intro i hi h
  have ih := (Ordered.prefix_iff M X Y i).mp h
  apply (Ordered.prefix_iff M X Y _).mpr
  intro j hj
  by_cases e : j = i
  · subst j
    exact (eq _ hi).mpr fun hd => step_agrees M η ho d (total M η ho z) hi hd
      (fun k hk => (eq _ (ltLe M hk hi.1)).mp (ih k hk))
  exact ih j ⟨(M.b11 _ _).mpr hj,e⟩

end Cone

end FeasibleLowerBounds.Internal.Oliveira
