module
public import FeasibleLowerBounds.Digit

/-! The positive-test catalogue. The term decodes a transversal of k disjoint blocks from each internal index below b^k. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Catalogue
open Small Descent Link Digit

def term (b : LFPNumTerm Γ) : ℕ → LFPNumTerm Γ → LFPStrTerm Γ
  | 0, _ => Partial.ones .zero
  | k+1, e =>
    let a := powTerm b k
    let v := LFPNumTerm.add (.mul (Layer.plus .zero k) b) (remTerm a b e)
    extendTerm (term b k (divTerm a b e)) (.mul (Layer.plus .zero (k+1)) b) v

variable (M : VPVModel.{u}) (b : M.Num)

def span (k : ℕ) := M.mul (num M k) b
def tail (k : ℕ) (e : M.Num) := Digit.div M (pow M b k) b e
def last (k : ℕ) (e : M.Num) := coord M b (num M k) (rem M (pow M b k) b e)
def set : ℕ → M.Num → M.Str
  | 0, _ => Count.empty M
  | k+1, e => Petal.extend M (set k (tail M b k e)) (span M b (k+1)) (last M b k e)

theorem term_spec (W : LFPNumTerm Γ) (k : ℕ) (e : LFPNumTerm Γ) (ρ : Context M Γ) :
    (term W k e).eval M.toLFPInterp ρ =
      set M (W.eval M.toLFPInterp ρ) k (e.eval M.toLFPInterp ρ) := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [term,extendTerm_spec,ih,div_spec,set]
    simp only [LFPNumTerm.eval,Layer.plus_spec,rem_spec,powTerm_spec]
    rfl

theorem span_succ (k : ℕ) : span M b (k+1) = M.add (span M b k) b := succMul _ _ _

theorem bits {k : ℕ} {e : M.Num} (v : M.Num) :
    M.bit (set M b (k+1) e) v ↔ M.lt v (span M b (k+1)) ∧
      (M.bit (set M b k (tail M b k e)) v ∨ v = last M b k e) :=
  Petal.extend_iff _ _ _ _ _

theorem short (k : ℕ) (e : M.Num) : M.le (M.len (set M b k e)) (span M b k) := by
  apply leFromBits
  intro v hv
  cases k with
  | zero => exact (Count.empty_bits _ _ hv).elim
  | succ k => exact ((bits _ _ _).mp hv).1

theorem split {k : ℕ} {e : M.Num} (h : M.lt e (pow M b (k+1))) :
    M.lt (tail M b k e) (pow M b k) ∧
    M.le (span M b k) (last M b k e) ∧ M.lt (last M b k e) (span M b (k+1)) := by
  obtain ⟨hi,hj,_⟩ := Digit.split M (pow M b k) b e h
  rw [span_succ]
  exact ⟨hi,M.b8 _ _,addStrictL M _ hj⟩

theorem before {k : ℕ} {e : M.Num} (h : M.lt e (pow M b (k+1))) :
    ¬ M.bit (set M b k (tail M b k e)) (last M b k e) := by
  intro hx
  exact (ltLe M (M.l1 _ _ hx) (M.le_trans (short M b _ _) (split M b h).2.1)).2 rfl

theorem size (k : ℕ) {e w : M.Num} (h : M.lt e (pow M b k)) (hw : M.le (span M b k) w) :
    Count.total M (set M b k e) w = num M k := by
  induction k generalizing e with
  | zero => exact Count.no_hits M fun i _ => Count.empty_bits M i
  | succ k ih =>
    obtain ⟨hi,hlo,hlt⟩ := split M b h
    have hl := M.le_trans (short M b k (tail M b k e)) hlo
    rw [Small.succ,← ih hi (M.le_trans hlo (M.le_trans hlt.1 hw))]
    apply Count.plusOne M (ltLe M hlt hw) _ (before M b h)
    intro j _
    rw [bits]
    refine ⟨And.right,fun hj => ⟨?_,hj⟩⟩
    rcases hj with hj|rfl
    · exact ltLe M (M.l1 _ _ hj) (M.le_trans hl hlt.1)
    · exact hlt


theorem inject (k : ℕ) {e f : M.Num} (he : M.lt e (pow M b k)) (hf : M.lt f (pow M b k))
    (h : ∀ v, M.bit (set M b k e) v → M.bit (set M b k f) v) : e = f := by
  induction k generalizing e f with
  | zero =>
    have z : ∀ i, M.lt i M.one → i = M.zero := by
      intro i hi
      rw [← zeroAdd M M.one] at hi
      exact M.b7 _ _ ((M.b11 _ _).mpr hi) (M.b9 _)
    exact (z e he).trans (z f hf).symm
  | succ k ih =>
    obtain ⟨het,hel,heu⟩ := split M b he
    obtain ⟨hft,hfl,_⟩ := split M b hf
    have eq : last M b k e = last M b k f := by
      have hh := h _ ((bits M b _).mpr ⟨heu,.inr rfl⟩)
      rcases ((bits M b _).mp hh).2 with hb|hb
      · exact ((ltLe M (M.l1 _ _ hb) (M.le_trans (short M b _ _) hel)).2 rfl).elim
      exact hb
    have et := ih het hft (by
      intro j hj
      have hv := ltLe M (M.l1 _ _ hj) (short M b _ _)
      have hx := h _ ((bits M b _).mpr ⟨ltLe M hv (M.le_trans hel heu.1),.inl hj⟩)
      exact ((bits M b _).mp hx).2.resolve_right (ltLe M hv hfl).2)
    have er := addCancelL M eq
    obtain ⟨_,_,ex⟩ := Digit.split M (pow M b k) b e he
    obtain ⟨_,_,fx⟩ := Digit.split M (pow M b k) b f hf
    unfold tail at et
    rw [et,er] at ex
    exact ex.symm.trans fx

theorem injective (k : ℕ) {e f : M.Num} (he : M.lt e (pow M b k)) (hf : M.lt f (pow M b k))
    (h : set M b k e = set M b k f) : e = f :=
  inject M b k he hf fun _ hv => h ▸ hv

end Catalogue

end Internal
end FeasibleLowerBounds
