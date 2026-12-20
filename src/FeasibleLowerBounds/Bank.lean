module
public import FeasibleLowerBounds.Tight

/-! Write back the result of compression into a fixed-width register. The register validity test is an open formula. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


def Sub.empty : Sub [] Γ := Sub.lift (fun v => nomatch v)
theorem Sub.empty_match (M : VPVModel.{u}) (ρ : Context M Γ) :
    Sub.empty.Matches M.toLFPInterp ρ ScopedEnv.empty :=
  ⟨(fun i => nomatch i),(fun i => nomatch i)⟩

namespace Bank
open Reduce Register Layer Layers Family
variable (M : VPVModel.{u})

structure Params (C r P : M.Num) (q : ℕ) : Prop where
  rank : r = Small.num M q
  rank_min : M.le (M.add M.one M.one) r
  demand : M.lt M.one P
  positive : M.le M.one (M.mul r P)
  capacity : M.le (M.mul (Small.num M (q+1)) (Descent.pow M (M.mul r P) q)) C
  enough : M.lt M.one C

def layer (w n r P : LFPNumTerm Γ) (T : LFPStrTerm Γ) : Sub Layer.Args Γ :=
  Sub.pushN w (Sub.pushN n (Sub.pushN r (Sub.pushN P (Sub.pushS T Sub.empty))))

theorem layer_spec (w n r P : LFPNumTerm Γ) (T : LFPStrTerm Γ) (ρ : Context M Γ) :
    (layer w n r P T).Matches M.toLFPInterp ρ
      (data M (T.eval M.toLFPInterp ρ) (w.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ)
        (r.eval M.toLFPInterp ρ) (P.eval M.toLFPInterp ρ)) :=
  (((((Sub.empty_match M ρ).pushS T).pushN P).pushN r).pushN n).pushN w

def well (q : ℕ) (w C r P : LFPNumTerm Γ) (X : LFPStrTerm Γ) :=
  let h := readTerm (.mul C w) C X
  let Y := getTerm (.mul C w) X
  (layer w h r P Y).propT (.and check.toOpen (clean (layers q)))

def finish (q : ℕ) (w N C r P : LFPNumTerm Γ) (T : LFPStrTerm Γ) :=
  let X := (layer w N r P T).strT (output q)
  putTerm (.mul C w) (readTerm (.mul N w) N X) (getTerm (.mul N w) X)

variable (w C r P : M.Num) (q : ℕ)

def good (X : M.Str) :=
  regular M (rows M w C X) w (h M w C X) r ∧ links M (rows M w C X) w (h M w C X) r P q

theorem well_spec (W B R H : LFPNumTerm Γ) (X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (well q W B R H X).Realize M.toLFPInterp ρ ↔
    good M (W.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ)
      (R.eval M.toLFPInterp ρ) (H.eval M.toLFPInterp ρ) q (X.eval M.toLFPInterp ρ) := by
  rw [well,(layer_spec M _ _ _ _ _ ρ).realize,OpenFormula.Realize,M.realize_toOpen,
    check_iff,clean_links]
  rfl

theorem height_le (X : M.Str) : M.le (h M w C X) C :=
  M.minNum_le (.var (.there .here)) marked (ScopedEnv.cons (M.mul C w) (ScopedEnv.cons C (Count.on M X)))

variable (T : M.Str) (N : M.Num)

def scratch := (output q).eval M.toLFPInterp (data M T w N r P)
def store :=
  let X := scratch M w r P q T N
  put M (M.mul C w) (h M w N X) (rows M w N X)

theorem finish_spec (W A B R H : LFPNumTerm Γ) (Y : LFPStrTerm Γ) (ρ : Context M Γ) :
    (finish q W A B R H Y).eval M.toLFPInterp ρ =
    store M (W.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ)
      (R.eval M.toLFPInterp ρ) (H.eval M.toLFPInterp ρ) q
      (Y.eval M.toLFPInterp ρ) (A.eval M.toLFPInterp ρ) := by
  rw [finish,put_spec,read_spec,get_spec,(layer_spec M _ _ _ _ _ ρ).evalS]
  rfl


structure Saved (X : M.Str) : Prop where
  fits : M.le (M.len X) (cap M w C)
  valid : good M w C r P q X

variable (hp : Params M C r P q) (ht : regular M T w N r) (hs : M.le (M.len T) (M.mul N w))
include hp ht hs

theorem writeback :
    let Y := scratch M w r P q T N
    let X := store M w C r P q T N
    M.le (M.len X) (cap M w C) ∧ h M w C X = h M w N Y ∧ rows M w C X = rows M w N Y := by
  have hcap := M.le_trans (compressed_storage M T w N r P q hp.rank hp.positive hp.demand ht hs)
    hp.capacity
  have bound := output_tight M T w N r P q hp.rank hp.demand ht hs
  exact ⟨Register.size M _ _ _ _ hcap,read_put M _ _ _ _ hcap,
    get_put M _ _ _ (M.le_trans bound (mulMonoR M hcap w))⟩

theorem saved : Saved M w C r P q (store M w C r P q T N) := by
  obtain ⟨hf,he,hx⟩ := writeback M w C r P q T N hp ht hs
  refine ⟨hf,?_⟩
  rw [good,he,hx]
  exact (complete M T w N r P q hp.rank hp.demand ht hs).2

theorem view_saved (A : M.Str → Prop) :
    Observe.view M w C A (store M w C r P q T N) ↔
      Observe.view M w N A (scratch M w r P q T N) := by
  obtain ⟨_,he,hx⟩ := writeback M w C r P q T N hp ht hs
  rw [Observe.view,he,hx]
  rfl

theorem positive (K : M.Str) (h₀ : Observe.sees M w (Simulation.included M w K) T N) :
    Observe.view M w C (Simulation.included M w K) (store M w C r P q T N) :=
  (view_saved M w C r P q T N hp ht hs _).mpr
    (Simulation.positive M w K T N r P q hp.rank hp.demand ht hs h₀)

theorem negative (G : M.Str) (hg : Simulation.requests M w G T N r P q)
    (h₁ : Observe.view M w C (Simulation.clique M w G) (store M w C r P q T N)) :
    Observe.sees M w (Simulation.clique M w G) T N :=
  Simulation.negative M w G T N r P q hp.rank hp.demand ht hs hg
    ((view_saved M w C r P q T N hp ht hs _).mp h₁)

end Bank

end Internal
end FeasibleLowerBounds
