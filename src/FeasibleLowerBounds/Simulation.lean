module
public import FeasibleLowerBounds.Observe

/-! The two graph tests through an entire compression. The negative direction names precisely the requests on active steps. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Simulation
open Observe Link Layer Layers Family Reduce

def subsetTest : Test :=
  let w := LFPNumTerm.var (Γ := [.str,.num,.str]) (.there .here)
  let v := LFPNumTerm.var (Γ := [.num,.str,.num,.str]) .here
  let X := LFPStrTerm.svar (Γ := [.num,.str,.num,.str]) (.there .here)
  let Y := LFPStrTerm.svar (Γ := [.num,.str,.num,.str]) (.there (.there (.there .here)))
  (Sigma0BFormula.bAll w (.imp (.bit X v) (.bit Y v))).toOpen

def graphTest : Test :=
  let w := LFPNumTerm.var (Γ := [.str,.num,.str]) (.there .here)
  let w' := LFPNumTerm.var (Γ := [.num,.str,.num,.str]) (.there (.there .here))
  let Δ := [Sort2.num,.num,.str,.num,.str]
  let u := LFPNumTerm.var (Γ := Δ) (.there .here)
  let v := LFPNumTerm.var (Γ := Δ) .here
  let n := LFPNumTerm.var (Γ := Δ) (.there (.there (.there .here)))
  let X := LFPStrTerm.svar (Γ := Δ) (.there (.there .here))
  let G := LFPStrTerm.svar (Γ := Δ) (.there (.there (.there (.there .here))))
  (Sigma0BFormula.bAll w (.bAll w' (.imp (.bit X u) (.imp (.bit X v)
    (.imp (.not (.eqNum u v)) (.bit G (.add (.mul u n) v))))))).toOpen

variable (M : VPVModel.{u}) (w : M.Num) (G : M.Str)

def included (X : M.Str) := ∀ i, M.lt i w → M.bit X i → M.bit G i

def clique (X : M.Str) := ∀ i, M.lt i w → ∀ j, M.lt j w →
  M.bit X i → M.bit X j → i ≠ j → M.bit G (coord M w i j)

theorem subset_spec : represents M w G subsetTest (included M w G) :=
  fun _ => M.realize_toOpen _ _

theorem graph_spec : represents M w G graphTest (clique M w G) :=
  fun _ => M.realize_toOpen _ _

theorem one_position {X : M.Str} (h : Count.total M X w = M.one)
    {i : M.Num} (hi : M.lt i w) (hx : M.bit X i) : Count.total M X i = M.zero := by
  have ht := Count.index_lt M hi hx
  rw [h,← zeroAdd M M.one] at ht
  exact M.b7 _ _ ((M.b11 _ _).mpr ht) (M.b9 _)

theorem singleton_clique {X : M.Str} (h : Count.total M X w = M.one) : clique M w G X := by
  intro i hi j hj hx hy hn
  exact (hn (Count.index_inj M hx hy
    ((one_position M w h hi hx).trans (one_position M w h hj hy).symm))).elim

variable (T : M.Str) (N r P : M.Num) (q : ℕ)

theorem normalized (h : clique M w G (R M T w N r P q)) : clique M w G (U M T w N r P q) := by
  rcases norm_eq M T w N r P q with ⟨hc,_⟩|⟨_,he⟩
  · exact singleton_clique _ _ _ hc
  · exact he ▸ h

theorem smaller {i : M.Num} (hi : contains M T w i (U M T w N r P q))
    (hk : included M w G (row M T w i)) : included M w G (R M T w N r P q) := by
  intro j hj hb
  rcases norm_eq M T w N r P q with ⟨_,he⟩|⟨_,he⟩ <;> rw [he] at hb
  · exact (Count.empty_bits _ _ hb).elim
  exact hk j hj ((entry _ _ _ _ _).mpr ⟨hj,hi j hj hb⟩)


/-- A requirement for each actual compression. The original core appears here,
including when a singleton is replaced by the empty set. -/
def requests :=
  ∀ i, M.lt i N →
    let X := state M T w N r P q i
    let S := Reduce.rows M w N X
    let m := h M w N X
    ¬done M w N r P q X → clique M w G (U M S w m r P q) →
    ∃ j, M.lt j m ∧ M.bit (D M S w m r P q) j ∧ clique M w G (row M S w j)

variable (hr : r = Descent.shift M M.zero q) (hp : M.lt M.one P)
  (ht : regular M T w N r) (hs : M.le (M.len T) (M.mul N w))

include hr hp ht hs in
theorem positive (h₀ : sees M w (included M w G) T N) :
    view M w N (included M w G) ((output q).eval M.toLFPInterp (data M T w N r P)) := by
  rw [output_spec]
  apply forward M T w N r P q G (subset_spec M w G) _ ((reading_zero M T w N r P q hs).mpr h₀)
  intro i _ hi
  rw [transition M T w N r P q hr hp ht hs]
  let X := state M T w N r P q i
  let S := Reduce.rows M w N X
  let m := h M w N X
  by_cases hx : done M w N r P q X
  · rw [freeze M T w N r P q i hx]
    exact hi
  have hv := Reduce.invariant M T w N r P q hr hp ht hs i
  obtain ⟨_,_,_,hg,_⟩ := Layers.extract M S w m r P q hr hv.2.2.1.1 hx
  apply (active_view M T w N r P q hr hp i X hv hx).mpr
  apply to_replacement M S w m _ _ (short M S w m r P q hx) _ hi
  intro j hj hd hrow
  exact smaller M w G S m r P q (hg.2.1 j hj hd).2 hrow

include hr hp ht hs in
theorem negative (hg : requests M w G T N r P q)
    (hf : view M w N (clique M w G) ((output q).eval M.toLFPInterp (data M T w N r P))) :
    sees M w (clique M w G) T N := by
  rw [output_spec] at hf
  apply (reading_zero M T w N r P q hs).mp
  apply backward M T w N r P q G (graph_spec M w G) _ hf
  intro i hi hb
  rw [transition M T w N r P q hr hp ht hs] at hb
  let X := state M T w N r P q i
  let S := Reduce.rows M w N X
  let m := h M w N X
  by_cases hx : done M w N r P q X
  · rw [freeze M T w N r P q i hx] at hb
    exact hb
  have hv := Reduce.invariant M T w N r P q hr hp ht hs i
  have hnew := (active_view M T w N r P q hr hp i X hv hx).mp hb
  apply from_replacement M S w m _ _ (short M S w m r P q hx) _ hnew
  intro hc
  obtain ⟨j,hj,_,hj'⟩ := hg i hi hx (normalized M w G S m r P q hc)
  exact ⟨j,hj,hj'⟩

end Simulation

end Internal
end FeasibleLowerBounds
