module
public import FeasibleLowerBounds.Conditional

/-! Internal link detection and extraction of a legal bundle across all layers of a fixed-rank table. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Layers
open Layer Descent Link

abbrev Index := ℕ × ℕ
abbrev Field := ℕ → ℕ → LFPStrTerm Layer.Args

def layers (q : ℕ) := (List.range (q+1)).flatMap fun j =>
  (List.range (q+1-j)).map fun d => (j,d)

theorem mem_layers {q j d : ℕ} : (j,d) ∈ layers q ↔ j+d ≤ q := by
  simp [layers,List.mem_flatMap]
  omega

def test (p : Index) : OpenFormula Layer.Args :=
  (Sub.pushS (key p.1 p.2) (Sub.lift (fun v => v))).propT (bad p.1 p.2)

def clean : List Index → OpenFormula Layer.Args
  | [] => .eqNum .zero .zero
  | p :: l => .and (.not (test p)) (clean l)

def pick (F : Field) : List Index → LFPStrTerm Layer.Args
  | [] => Partial.ones .zero
  | p :: l => Branch.cond (test p) (F p.1 p.2) (pick F l)

variable (M : VPVModel.{u}) (T : M.Str) (w N r P : M.Num)

theorem test_iff (j d : ℕ) :
    (test (j,d)).Realize M.toLFPInterp (data M T w N r P) ↔
      existsBad M T w N r P j d := by
  have h : (Sub.lift (fun v => v)).Matches M.toLFPInterp (data M T w N r P)
      (data M T w N r P) := ⟨fun _ => rfl,fun _ => rfl⟩
  exact ((h.pushS (key j d)).realize (bad j d)).trans
    ((bad_iff M T w N r P j d _).trans (detect M T w N r P j d).symm)

theorem clean_iff (l : List Index) :
    (clean l).Realize M.toLFPInterp (data M T w N r P) ↔
      ∀ p ∈ l, ¬existsBad M T w N r P p.1 p.2 := by
  induction l with
  | nil => simp [clean,OpenFormula.Realize]
  | cons p l ih =>
    obtain ⟨j,d⟩ := p
    simp only [clean,OpenFormula.Realize,test_iff,ih,List.forall_mem_cons]

def links (q : ℕ) :=
  ∀ j d, j+d ≤ q → ∀ U, M.le (M.len U) w → Count.total M U w = shift M M.zero j →
    M.le (count M T N w (size M j d) U) (pow M (M.mul r P) d)

theorem clean_links (q : ℕ) :
    (clean (layers q)).Realize M.toLFPInterp (data M T w N r P) ↔ links M T w N r P q := by
  rw [clean_iff]
  constructor
  · intro h j d hj U hu he
    by_contra hn
    exact h (j,d) (mem_layers.mpr hj) ⟨U,hu,he,notLe M hn⟩
  · rintro h ⟨j,d⟩ hm ⟨U,hu,he,hb⟩
    exact hb.2 (M.b7 _ _ hb.1 (h j d (mem_layers.mp hm) U hu he))

theorem pick_some (l : List Index)
    (h : ¬ (clean l).Realize M.toLFPInterp (data M T w N r P)) :
    ∃ p ∈ l, existsBad M T w N r P p.1 p.2 ∧
      ∀ F, run M T w N r P (pick F l) = run M T w N r P (F p.1 p.2) := by
  induction l with
  | nil => exact (h rfl).elim
  | cons p l ih =>
    by_cases he : (test p).Realize M.toLFPInterp (data M T w N r P)
    · exact ⟨p,.head _,(test_iff M T w N r P p.1 p.2).mp he,
        fun F => Branch.cond_yes M _ _ _ _ he⟩
    obtain ⟨k,hk,hb,heq⟩ := ih (fun hc => h ⟨he,hc⟩)
    exact ⟨k,.tail _ hk,hb,fun F => (Branch.cond_no M _ _ (F p.1 p.2)
      (pick F l) he).trans (heq F)⟩


theorem shift_add (a : M.Num) (j d : ℕ) :
    shift M (shift M a j) d = shift M a (j+d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (fun x => M.add x M.one) ih

theorem shift_mono (a : M.Num) {i j : ℕ} (h : i ≤ j) :
    M.le (shift M a i) (shift M a j) := by
  induction h with
  | refl => exact reflN _ _
  | step _ ih => exact M.le_trans ih (succN M _).1

def found (q : ℕ) (U D : M.Str) :=
  ∃ t, M.le t r ∧ M.lt (Count.total M U w) t ∧ Selection.good M T U w N t P D ∧
    ∃ j d, j+d ≤ q ∧ t = size M j d

theorem extract (q : ℕ) (hr : r = shift M M.zero q) (hu : uniqueRows M T N w)
    (h : ¬ (clean (layers q)).Realize M.toLFPInterp (data M T w N r P)) :
    found M T w N r P q (run M T w N r P (pick core (layers q)))
      (run M T w N r P (pick petals (layers q))) := by
  obtain ⟨⟨j,d⟩,hj,hb,he⟩ := pick_some M T w N r P _ h
  have ht : M.le (size M j d) r := by
    rw [hr,size,shift_add]
    exact shift_mono M _ (mem_layers.mp hj)
  obtain ⟨hg,hs⟩ := Layer.extract M T w N r P j d hu ht hb
  rw [he core,he petals]
  exact ⟨_,ht,hg,hs,j,d,mem_layers.mp hj,rfl⟩

theorem dichotomy (q : ℕ) (hr : r = shift M M.zero q) (hu : uniqueRows M T N w) :
    links M T w N r P q ∨
    found M T w N r P q (run M T w N r P (pick core (layers q)))
      (run M T w N r P (pick petals (layers q))) := by
  rw [← clean_links]
  exact or_iff_not_imp_left.mpr (extract M T w N r P q hr hu)

end Layers

end Internal
end FeasibleLowerBounds
