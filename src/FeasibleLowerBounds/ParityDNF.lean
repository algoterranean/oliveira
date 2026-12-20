module
public import FeasibleLowerBounds.PetalRequests

/-! Canonical signed rows on a support. Inputs outside the support use the old preset. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

open Signed

def Agree (W : VSet) (x y : Bits) := ∀ i ∈ W, x i = y i

def Local (U : VSet) (a : Bits) (W : VSet) (f : Bits → Bool) :=
  ∀ x y, Extends U a x → Extends U a y → Agree W x y → f x = f y

def patch (a : Bits) (W T : VSet) : Bits :=
  fun i => if i ∈ W then decide (i ∈ T) else a i

def code (T : VSet) (i : ℕ) := 2*i + if i ∈ T then 1 else 0

def line (W T : VSet) := W.image (code T)

def table (a : Bits) (W : VSet) (f : Bits → Bool) (c : Bool) :=
  (W.powerset.filter fun T => f (patch a W T) = c).image (line W)

variable {U W T : VSet} {a x y : Bits} {r : ℕ} {f : Bits → Bool} {c : Bool}

@[simp] theorem coord (T : VSet) (i : ℕ) : code T i / 2 = i := by
  unfold code; split <;> omega

@[simp] theorem sign (T : VSet) (i : ℕ) : code T i % 2 = 1 ↔ i ∈ T := by
  by_cases h : i ∈ T <;> simp [code,h]

theorem line_fit (hw : W.card ≤ r) (hs : W ⊆ U) (T : VSet) : Fit U r (line W T) := by
  refine ⟨card_image_le.trans hw,?_,?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    simpa using hs hj
  · intro i hi j hj he
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    obtain ⟨w,_,rfl⟩ := mem_image.mp hj
    simp only [coord] at he
    rw [he]

theorem line_iff : holds x (line W T) ↔ Agree W x (patch a W T) := by
  constructor
  · intro h i hi
    have hh := h _ (mem_image_of_mem (code T) hi)
    simpa [patch,hi] using hh
  · intro h i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    simpa [patch,hv] using h v hv

theorem table_iff (hs : W ⊆ U) (hl : Local U a W f) (hx : Extends U a x) :
    accepts x (table a W f c) ↔ f x = c := by
  have fixed (T : VSet) : Extends U a (patch a W T) := by
    intro i hi
    simp [patch,show i ∉ W from fun h => hi (hs h)]
  constructor
  · rintro ⟨S,hS,h⟩
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    exact (hl _ _ hx (fixed T) (line_iff.mp h)).trans (mem_filter.mp hT).2
  · intro he
    let T := W.filter (fun i => x i = true)
    have h : Agree W x (patch a W T) := by
      intro i hi
      simp [patch,T,hi]
    exact ⟨line W T,mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _),(hl _ _ hx (fixed T) h).symm.trans he⟩),
      line_iff.mpr h⟩

theorem congr_dnf {F : Family} {R : VSet} {b : Bits} (hx : Extends R b x) (hy : Extends R b y)
    (h : Agree (touch F ∩ R) x y) : accepts x F ↔ accepts y F := by
  have hh (S) (hs : S ∈ F) : holds x S ↔ holds y S := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    have e : x (i/2) = y (i/2) := by
      by_cases hm : i/2 ∈ R
      · exact h _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨S,hs,mem_image_of_mem _ hi⟩,hm⟩)
      exact (hx _ hm).trans (hy _ hm).symm
    rw [e]
  exact exists_congr fun S => and_congr_right (hh S)

end FeasibleLowerBounds.Parity
