module
public import FeasibleLowerBounds.Ports

/-! The internal adjacency representation, a fixed-size clique test and the graph of a single planted clique. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Graph
open Link Simulation
variable (M : VPVModel.{u}) (w : M.Num) (G : M.Str)

def simple :=
  M.le (M.len G) (M.mul w w) ∧ (∀ i, M.lt i w → ¬ M.bit G (coord M w i i)) ∧
  ∀ i, M.lt i w → ∀ j, M.lt j w → (M.bit G (coord M w i j) ↔ M.bit G (coord M w j i))

def has (k : ℕ) :=
  ∃ S, M.le (M.len S) w ∧ Count.total M S w = Small.num M k ∧ clique M w G S

def target (k : ℕ) : Observe.Test :=
  let W := LFPNumTerm.var (Γ := [.str,.num,.str]) (.there .here)
  let S := LFPStrTerm.svar (Γ := [.str,.num,.str]) .here
  .and (.leNum (.len S) W)
    (.and (.eqNum (Count.term S W) (Layer.plus .zero k)) graphTest)

def data : Context M [.num,.str] := ScopedEnv.cons w (Count.on M G)

def check (k : ℕ) : OpenFormula (Search.Args [.num,.str]) :=
  Search.result (target k) (Search.seek (target k) k)

def test (k : ℕ) (W : LFPNumTerm Γ) (E : LFPStrTerm Γ) :=
  let σ := Sub.pushN W (Sub.pushS (Partial.ones .zero)
    (Sub.pushN W (Sub.pushS E Sub.empty)))
  σ.propT (check k)

theorem target_iff (k : ℕ) (S : M.Str) :
    Search.holds M (data M w G) (target k) S ↔
      M.le (M.len S) w ∧ Count.total M S w = Small.num M k ∧ clique M w G S := by
  rw [Search.holds,target,OpenFormula.Realize,OpenFormula.Realize,OpenFormula.Realize,
    OpenFormula.Realize,Layer.plus_spec]
  exact and_congr Iff.rfl (and_congr Iff.rfl (graph_spec M w G S))

theorem check_iff (k : ℕ) :
    (check k).Realize M.toLFPInterp (Search.arg M (data M w G) w (Count.empty M)) ↔
      has M w G k := by
  rw [check,Search.result_spec]
  constructor
  · intro h
    exact ⟨_,(target_iff M w G k _).mp h⟩
  rintro ⟨S,hl,hs,hg⟩
  exact Search.from_empty M (data M w G) w (target k) S k hl hs.symm
    ((target_iff M w G k S).mpr ⟨hl,hs,hg⟩)

theorem test_spec (k : ℕ) (W : LFPNumTerm Γ) (E : LFPStrTerm Γ) (ρ : Context M Γ) :
    (test k W E).Realize M.toLFPInterp ρ ↔
      has M (W.eval M.toLFPInterp ρ) (E.eval M.toLFPInterp ρ) k := by
  have he := ((((Sub.empty_match M ρ).pushS E).pushN W).pushS (Partial.ones .zero)).pushN W
  rw [test,he.realize]
  exact check_iff M _ _ k

def pair : Sigma0BFormula (Matrix.Cell [.str]) :=
  let K := LFPStrTerm.svar (Γ := Matrix.Cell [.str]) (.there (.there .here))
  let i := LFPNumTerm.var (Γ := Matrix.Cell [.str]) (.there .here)
  let j := LFPNumTerm.var (Γ := Matrix.Cell [.str]) .here
  .and (.not (.eqNum i j)) (.and (.bit K i) (.bit K j))

def plantTerm (W : LFPNumTerm Γ) (K : LFPStrTerm Γ) :=
  LFPStrTerm.compStr Matrix.cap (Matrix.code pair) (.consNum W (.consNum W (.consStr K .nil)))

variable (K : M.Str)
def plant := Matrix.make M pair (Count.on M K) w w

theorem plant_spec (W : LFPNumTerm Γ) (S : LFPStrTerm Γ) (ρ : Context M Γ) :
    (plantTerm W S).eval M.toLFPInterp ρ =
    plant M (W.eval M.toLFPInterp ρ) (S.eval M.toLFPInterp ρ) := rfl

theorem edge {i j : M.Num} (hi : M.lt i w) (hj : M.lt j w) :
    M.bit (plant M w K) (coord M w i j) ↔ i ≠ j ∧ M.bit K i ∧ M.bit K j :=
  Matrix.at_cell M pair _ _ _ hi hj

theorem simple_plant : simple M w (plant M w K) := by
  refine ⟨Matrix.length _ _ _ _ _,fun i hi h => ((edge M w K hi hi).mp h).1 rfl,?_⟩
  intro i hi j hj
  rw [edge M w K hi hj,edge M w K hj hi,ne_comm]
  exact and_congr Iff.rfl and_comm

theorem has_plant (k : ℕ) (hl : M.le (M.len K) w) (hk : Count.total M K w = Small.num M k) :
    has M w (plant M w K) k :=
  ⟨K,hl,hk,fun _ hi _ hj hx hy hn => (edge M w K hi hj).mpr ⟨hn,hx,hy⟩⟩

theorem subset {S : M.Str} (hs : Count.total M S w ≠ M.one)
    (h : clique M w (plant M w K) S) : included M w K S := by
  intro i hi hx
  by_contra hn
  apply hs
  refine M.b7 _ _ (Count.singleton M S w ?_) (one_le M (Count.positive_of_hit M hi hx))
  have he (j : M.Num) (hj : M.lt j w) (hy : M.bit S j) : i = j := by
    by_contra hd
    exact hn ((edge M w K hi hj).mp (h i hi j hj hx hy hd)).2.1
  exact fun a ha h₁ b hb h₂ => (he a ha h₁).symm.trans (he b hb h₂)

end Graph

end Internal
end FeasibleLowerBounds
