module
public import FeasibleLowerBounds.ColorScan

/-! Join the two graph constructions in one term. Separate the arithmetic parameter estimates from the circuit argument. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


structure Bounds (M : VPVModel.{u}) (w H C r p b B : M.Num) (q : ℕ) : Prop where
  params : Bank.Params M C r (M.add p r) q
  span : M.le (Catalogue.span M b (q+1)) w
  charge : M.lt (M.mul H (Batch.charge M r (M.add p r) q)) (Descent.pow M b (q+1))
  fits : Product.Fits M B (Descent.pow M r q) p
  budget : ColorScan.budget M r p (M.mul H (M.mul C C)) B q

namespace Description

variable (J : Description Γ) (W C R p : LFPNumTerm Γ) (q : ℕ) (b B : LFPNumTerm Γ)
local notation "P" => LFPNumTerm.add p R
def coloring :=
  ColorScan.term q W R p (J.groups C) B (J.menu W C R p q)

def falsePositive := J.negativeGraph W C R P q (J.coloring W C R p q B)
def refute := Branch.cond (J.empty W C R P q)
  (J.miss W C R P q b) (J.falsePositive W C R p q B)

variable (M : VPVModel.{u}) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "D" => J.read M ρ
local notation "w" => W.eval E ρ
local notation "m" => C.eval E ρ
local notation "r" => R.eval E ρ
local notation "z" => p.eval E ρ
local notation "N" => M.mul (J.H.eval E ρ) (M.mul m m)
local notation "A" => B.eval E ρ
local notation "Y" => J.coloring W C R p q B

theorem negative (hp : Bank.Params M m r (M.add z r) q)
    (hf : Product.Fits M A (Descent.pow M r q) z)
    (hb : ColorScan.budget M r z N A q)
    (hv : (J.valid W).Realize E ρ) (hne : ¬(J.empty W C R P q).Realize E ρ) :
    let G := J.falsePositive W C R p q B
    Graph.simple M w (G.eval E ρ) ∧ ¬ (Graph.test (q+1) W G).Realize E ρ ∧
      (J.yes W G).Realize E ρ := by
  have ht := J.menu_valid W C R p q M ρ hp hv hne
  have hr := M.le_trans (M.b8 _ _) hp.rank_min
  have hz : Palette.total M w r (LFPStrTerm.eval E Y ρ) ∧ Menu.solved M w r z N q
      ((J.menu W C R p q).eval E ρ) (LFPStrTerm.eval E Y ρ) := by
    rw [coloring,ColorScan.term_spec]
    exact ColorScan.simultaneous M w r z N A q _ hr hp.rank hf ht hb
  have hs := J.from_menu W C R p q M ρ hp hv hne Y hz.1 hz.2
  have h₀ := (D).reserve_bound w m r (M.add z r) q hp ((J.valid_spec W M ρ).mp hv)
    (mt (J.empty_spec W C R P q M ρ).mpr hne)
  have h₁ := Palette.total_reserve M w r _ _ h₀ hz.1
  have hn := Palette.no_clique M w r _ q hp.rank h₁
  dsimp only
  rw [Graph.test_spec,yes_spec,falsePositive,negative_spec]
  dsimp only at hs
  rw [negative_spec] at hs
  refine ⟨hs.1,hn,?_⟩
  by_contra h
  exact hs.2 ⟨fun hy => (h hy).elim,fun ht => (hn ht).elim⟩

theorem sound (h : Bounds M w (J.H.eval E ρ) m r z (b.eval E ρ) A q)
    (hv : (J.valid W).Realize E ρ) :
    let G := J.refute W C R p q b B
    Graph.simple M w (G.eval E ρ) ∧
      ¬ ((J.yes W G).Realize E ρ ↔ (Graph.test (q+1) W G).Realize E ρ) := by
  dsimp only
  rw [yes_spec,Graph.test_spec,refute]
  by_cases he : (J.empty W C R P q).Realize E ρ
  · rw [Branch.cond_yes M _ _ _ _ he]
    have hk := J.positive W C R P q M ρ b h.params h.span h.charge hv he
    dsimp only at hk
    rw [Graph.test_spec,yes_spec] at hk
    exact ⟨hk.1,fun hf => hk.2.2 (hf.mpr hk.2.1)⟩
  rw [Branch.cond_no M _ _ _ _ he]
  have hk := J.negative W C R p q B M ρ h.params h.fits h.budget hv he
  dsimp only at hk
  rw [Graph.test_spec,yes_spec] at hk
  exact ⟨hk.1,fun hf => hk.2.1 (hf.mp hk.2.2)⟩

end Description

end Internal
end FeasibleLowerBounds
