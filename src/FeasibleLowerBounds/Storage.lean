module
public import FeasibleLowerBounds.Union

/-! Storage for compressed families in every VPV model and a fixed-rank enumeration of possible intersections. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Layers
open Link Descent Family Small
variable (M : VPVModel.{u}) (T : M.Str) (w N r P : M.Num) (q : ℕ)

def layerFlags (j : ℕ) := flags M T N w (num M j) (Count.empty M)

theorem membership (j : ℕ) (i : M.Num) :
    M.bit (layerFlags M T w N j) i ↔ M.lt i N ∧ width M T w i = num M j := by
  rw [layerFlags,matches_iff]
  exact and_congr Iff.rfl ⟨And.left,fun h => ⟨h,fun v _ he => (Count.empty_bits M v he).elim⟩⟩

theorem size_eq (j d : ℕ) : Layer.size M j d = num M (j+d) := shift_add M _ j d

theorem layer_bound (hl : links M T w N r P q) {j : ℕ} (hj : j ≤ q) :
    M.le (Count.total M (layerFlags M T w N j) N) (pow M (M.mul r P) j) := by
  have he : M.len (Count.empty M) = M.zero := Partial.length_ones M .zero ScopedEnv.empty
  have hh := hl 0 j (by omega) (Count.empty M) (by rw [he]; exact M.b9 _)
    (Count.no_hits M (fun i _ => Count.empty_bits M i))
  rw [size_eq,Nat.zero_add] at hh
  exact hh

theorem storage (hr : r = num M q) (ha : M.le M.one (M.mul r P))
    (ht : regular M T w N r) (hl : links M T w N r P q) :
    M.le N (M.mul (num M (q+1)) (pow M (M.mul r P) q)) := by
  have he := Count.cover M N (Count.allOnes M N) (List.range (q+1))
    (fun j i => width M T w i = num M j) (pow M (M.mul r P) q)
    (by
      intro j hj
      have hj' : j ≤ q := Nat.le_of_lt_succ (List.mem_range.mp hj)
      exact ⟨layerFlags M T w N j,M.le_trans (layer_bound M T w N r P q hl hj')
        (pow_mono M ha hj'),fun i hi he => (membership _ _ _ _ _ _).mpr ⟨hi,he⟩⟩)
    (by
      intro i hi _
      obtain ⟨j,hj,he⟩ := below M (hr ▸ (ht.2 i hi).1 : M.le (width M T w i) (num M q))
      exact ⟨j,List.mem_range.mpr (by omega),he⟩)
  rw [Count.full M N _ (Count.all_bits M N),List.length_range,mulComm] at he
  exact he

theorem compressed_storage (hr : r = num M q) (ha : M.le M.one (M.mul r P))
    (hp : M.lt M.one P) (ht : regular M T w N r) (hs : M.le (M.len T) (M.mul N w)) :
    let X := (Reduce.output q).eval M.toLFPInterp (Layer.data M T w N r P)
    M.le (Reduce.h M w N X) (M.mul (num M (q+1)) (pow M (M.mul r P) q)) := by
  obtain ⟨_,ht',hl⟩ := Reduce.complete M T w N r P q hr hp ht hs
  exact storage M _ _ _ _ _ _ hr ha ht' hl

end Layers


namespace Count
open Small

variable (M : VPVModel.{u}) (X : M.Str) (w : M.Num)

theorem enumerate (i : ℕ) (hi : M.le (num M i) (total M X w)) :
    ∃ l : List M.Str, l.length = 2^i ∧ ∀ Y, ∃ Z ∈ l, ∀ j,
      M.bit Z j ↔ M.bit (inter M w X Y) j ∧ M.lt (total M X j) (num M i) := by
  induction i with
  | zero =>
    refine ⟨[empty M],rfl,fun Y => ⟨_,.head _,fun j => ?_⟩⟩
    exact iff_of_false (empty_bits M _) (fun h => ltZero M _ h.2)
  | succ i ih =>
    have hi' : M.lt (num M i) (total M X w) := (succ_le M).mp hi
    obtain ⟨v,hv,hx,he⟩ := index_surj M hi'
    obtain ⟨l,hl,hs⟩ := ih hi'.1
    refine ⟨l ++ l.map (fun Z => Petal.extend M Z w v),by
      rw [List.length_append,List.length_map,hl,Nat.pow_succ,Nat.mul_two],?_⟩
    intro Y
    obtain ⟨Z,hz,hZ⟩ := hs Y
    have lift (j : M.Num) : M.bit Z j → M.bit (inter M w X Y) j ∧
        M.lt (total M X j) (num M (i+1)) := fun h =>
      ⟨((hZ j).mp h).1,(M.b11 _ _).mp ((hZ j).mp h).2.1⟩
    have split (j : M.Num) (hj : M.bit (inter M w X Y) j)
        (hk : M.lt (total M X j) (num M (i+1))) : M.bit Z j ∨ j = v := by
      by_cases h : total M X j = num M i
      · exact .inr (index_inj M ((and_iff _ _ _ _ _).mp hj).2.1 hx (h.trans he.symm))
      exact .inl ((hZ j).mpr ⟨hj,(M.b11 _ _).mpr hk,h⟩)
    by_cases hy : M.bit Y v
    · refine ⟨_,List.mem_append_right _ (List.mem_map_of_mem (f := fun Z => Petal.extend M Z w v) hz),?_⟩
      intro j
      rw [Petal.extend_iff]
      refine ⟨?_,fun h => ⟨((and_iff _ _ _ _ _).mp h.1).1,split j h.1 h.2⟩⟩
      rintro ⟨_,h|rfl⟩
      · exact lift _ h
      · exact ⟨(and_iff _ _ _ _ _).mpr ⟨hv,hx,hy⟩,(M.b11 _ _).mp (he ▸ reflN _ _)⟩
    refine ⟨Z,List.mem_append_left _ hz,fun j => ⟨lift j,fun h => ?_⟩⟩
    rcases split j h.1 h.2 with hz|rfl
    · exact hz
    · exact (hy ((and_iff _ _ _ _ _).mp h.1).2.2).elim

theorem intersections {i : ℕ} (hi : total M X w = num M i) :
    ∃ l : List M.Str, l.length = 2^i ∧ ∀ Y, inter M w X Y ∈ l := by
  obtain ⟨l,hl,h⟩ := enumerate M X w i (hi ▸ reflN _ _)
  refine ⟨l,hl,fun Y => ?_⟩
  obtain ⟨Z,hz,hZ⟩ := h Y
  have he : Z = inter M w X Y := by
    apply M.str_ext
    intro j
    rw [hZ]
    refine ⟨And.left,fun hx => ⟨hx,?_⟩⟩
    obtain ⟨hj,hx,_⟩ := (and_iff _ _ _ _ _).mp hx
    rw [← hi]
    exact index_lt M hj hx
  exact he ▸ hz

end Count

end Internal
end FeasibleLowerBounds
