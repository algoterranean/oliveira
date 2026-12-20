module
public import FeasibleLowerBounds.Inputs

/-! The source test on a legal row reads a constant or one ordinary undirected edge. Every unordered pair is available. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Literal
open Link Simulation
variable (M : VPVModel.{u}) (w : M.Num) (X : M.Str)

def pair (i j : M.Num) :=
  M.lt i w ∧ M.lt j w ∧ i ≠ j ∧ ∀ v, M.lt v w → (M.bit X v ↔ v = i ∨ v = j)

theorem extract (h : Count.total M X w = M.add M.one M.one) :
    ∃ i j, pair M w X i j := by
  have h₁ := succN M M.one
  have h₀ := ltLe M (Signal.zero_lt M) h₁.1
  rw [← h] at h₀ h₁
  obtain ⟨i,hi,ha,he⟩ := Count.index_surj M h₀
  obtain ⟨j,hj,hb,hf⟩ := Count.index_surj M h₁
  refine ⟨i,j,hi,hj,?_,?_⟩
  · intro hij
    rw [hij,hf] at he
    exact (Signal.zero_lt M).2 he.symm
  intro v hv
  constructor
  · intro hh
    have hl := Count.index_lt M hv hh
    rw [h] at hl
    by_cases hx : Count.total M X v = M.one
    · exact .inr (Count.index_inj M hh hb (hx.trans hf.symm))
    have hy := Source.zero_of_lt_one M (i := Count.total M X v) ⟨(M.b11 _ _).mpr hl,hx⟩
    exact .inl (Count.index_inj M hh ha (hy.trans he.symm))
  rintro (rfl | rfl)
  · exact ha
  · exact hb

theorem edge {i j : M.Num} (h : pair M w X i j) {G : M.Str} (hg : Graph.simple M w G) :
    clique M w G X ↔ M.bit G (coord M w i j) := by
  obtain ⟨hi,hj,hne,h⟩ := h
  refine ⟨fun ha => ha i hi j hj ((h _ hi).mpr (.inl rfl)) ((h _ hj).mpr (.inr rfl)) hne,?_⟩
  intro hx a ha b hb hu hv hab
  rcases (h a ha).mp hu with rfl|rfl <;> rcases (h b hb).mp hv with rfl|rfl
  · exact (hab rfl).elim
  · exact hx
  · exact (hg.2.2 _ hi _ hj).mp hx
  · exact (hab rfl).elim

def rowPair (i j : M.Num) := Petal.extend M (Petal.extend M (Count.empty M) w i) w j

theorem available {i j : M.Num} (hi : M.lt i w) (hj : M.lt j w) (hne : i ≠ j) :
    let S := rowPair M w i j
    M.le (M.len S) w ∧ Source.legal M w S ∧ pair M w S i j := by
  refine ⟨M.compStr_len_le _ _ _,Or.inr ?_,hi,hj,hne,?_⟩
  · have he : ¬M.bit (Petal.extend M (Count.empty M) w i) j := by
      rw [Petal.extend_iff]
      simp [Count.empty_bits,Ne.symm hne]
    rw [rowPair,Count.extend M hj he,Count.extend M hi (Count.empty_bits M _),
      Count.no_hits M (fun a _ => Count.empty_bits M a),zeroAdd]
  intro v hv
  rw [rowPair,Petal.extend_iff,Petal.extend_iff]
  simp [hv,Count.empty_bits]


variable (A : Source.ListIn M) (H i : M.Num)

def read (G : M.Str) := Signal.on M (row M (Source.bits M w A G H) M.one i)

theorem classify (hi : M.lt i H) (h : Source.valid M w A i) :
    (∀ G, ¬read M w A H i G) ∨ (∀ G, read M w A H i G) ∨
    ∃ a b, pair M w (Source.vertices M w A i) a b ∧
      ∀ G, Graph.simple M w G → (read M w A H i G ↔ M.bit G (coord M w a b)) := by
  by_cases ha : M.bit A.mask i
  case neg => exact .inl fun G hh => ha ((Source.bits_at M w A G H i hi).mp hh).1
  right
  rcases h ha with hx | hx
  · left
    intro G
    apply (Source.bits_at M w A G H i hi).mpr
    exact ⟨ha,fun j hj _ _ hh => ((Count.zero_iff _ _ _).mp hx j hj hh).elim⟩
  obtain ⟨a,b,hp⟩ := extract M w _ hx
  right
  refine ⟨a,b,hp,fun G hg => ?_⟩
  exact (Source.bits_at M w A G H i hi).trans
    ((and_iff_right ha).trans (edge M w _ hp hg))

end Literal

namespace Wire
open Link
variable (M : VPVModel.{u}) (H w : M.Num) (D X T : M.Str) (i : M.Num)

theorem single_ref {j : M.Num} (hj : M.lt j i)
    (h : ∀ k, M.lt k i → (M.bit (row M D H i) k ↔ k = j)) :
    port M H w D X T i = row M T w j := by
  have ha : M.lt (index M H D i) i :=
    (Count.positive_iff _ _ _).mp (Count.positive_of_hit M hj ((h _ hj).mpr rfl))
  rw [earlier M H w D X T i ha,(h _ ha).mp (Count.first_hit M ha)]

theorem no_ref (h : ∀ k, M.lt k i → ¬M.bit (row M D H i) k) :
    port M H w D X T i = row M X w i :=
  external M H w D X T i (fun ha => h _ ha (Count.first_hit M ha))

end Wire


end Internal
end FeasibleLowerBounds
