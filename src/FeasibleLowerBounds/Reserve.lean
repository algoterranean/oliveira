module
public import FeasibleLowerBounds.Palette

/-! Reserve the first output term by giving each of its vertices its prefix rank. Colors elsewhere are untouched. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Palette
open Link

abbrev Reserve := [Sort2.num,.str,.str]
def mark : Sigma0BFormula (Matrix.Cell Reserve) :=
  let i := LFPNumTerm.var (Γ := Matrix.Cell Reserve) (.there .here)
  let c := LFPNumTerm.var (Γ := Matrix.Cell Reserve) .here
  let r := LFPNumTerm.var (Γ := Matrix.Cell Reserve) (.there (.there .here))
  let S := LFPStrTerm.svar (Γ := Matrix.Cell Reserve) (.there (.there (.there .here)))
  let Y := LFPStrTerm.svar (Γ := Matrix.Cell Reserve) (.there (.there (.there (.there .here))))
  .or (.and (.bit S i) (.eqNum c (Count.term S i)))
    (.and (.not (.bit S i)) (.bit Y (.add (.mul i r) c)))

def reserveTerm (w r : LFPNumTerm Γ) (S Y : LFPStrTerm Γ) :=
  LFPStrTerm.compStr Matrix.cap (Matrix.code mark)
    (.consNum r (.consNum w (.consNum r (.consStr S (.consStr Y .nil)))))

variable (M : VPVModel.{u}) (w r : M.Num) (S Y : M.Str)

def reserve := Matrix.make M mark (ScopedEnv.cons r (ScopedEnv.cons S (Count.on M Y))) r w

theorem reserve_spec (W R : LFPNumTerm Γ) (X Z : LFPStrTerm Γ) (ρ : Context M Γ) :
    (reserveTerm W R X Z).eval M.toLFPInterp ρ =
      reserve M (W.eval M.toLFPInterp ρ) (R.eval M.toLFPInterp ρ)
        (X.eval M.toLFPInterp ρ) (Z.eval M.toLFPInterp ρ) := rfl

theorem bits {i c : M.Num} (hi : M.lt i w) (hc : M.lt c r) :
    M.bit (row M (reserve M w r S Y) r i) c ↔
    (M.bit S i ∧ c = Count.total M S i) ∨ (¬M.bit S i ∧ M.bit Y (coord M r i c)) := by
  rw [entry,and_iff_right hc]
  exact Matrix.at_cell _ _ _ _ _ hi hc

theorem free {i : M.Num} (hi : M.lt i w) (hs : ¬M.bit S i) :
    color M r (reserve M w r S Y) i = color M r Y i := by
  have he : row M (reserve M w r S Y) r i = row M Y r i := by
    apply Compact.row_ext M r (Compact.row_short _ _ _ _) (Compact.row_short _ _ _ _)
    intro c hc
    rw [bits M w r S Y hi hc,entry]
    simp [hs,hc]
  rw [color,he]
  rfl

theorem exact_color {i c : M.Num} (hc : M.lt c r)
    (h : ∀ j, M.lt j r → (M.bit (row M Y r i) j ↔ j = c)) :
    color M r Y i = c := by
  have hh := (h c hc).mpr rfl
  have h0 := (Count.positive_iff _ _ _).mp (Count.positive_of_hit M hc hh)
  exact (h _ h0).mp (Count.first_hit _ h0)

variable (hs : M.le (Count.total M S w) r)
include hs

theorem reserved {i : M.Num} (hi : M.lt i w) (hb : M.bit S i) :
    color M r (reserve M w r S Y) i = Count.total M S i := by
  apply exact_color M r _ (ltLe M (Count.index_lt M hi hb) hs)
  intro j hj
  rw [bits M w r S Y hi hj]
  simp [hb]

theorem total_reserve (ht : total M w r Y) : total M w r (reserve M w r S Y) := by
  intro i hi
  by_cases hb : M.bit S i
  · rw [reserved M w r S Y hs hi hb]
    exact ltLe M (Count.index_lt M hi hb) hs
  rw [free M w r S Y hi hb]
  exact ht i hi

theorem rainbow_reserve : rainbow M w r (reserve M w r S Y) S := by
  intro i hi hx j hj hy he
  rw [reserved M w r S Y hs hi hx,reserved M w r S Y hs hj hy] at he
  exact Count.index_inj M hx hy he

end Palette


namespace Board
open Reduce Link Palette
variable {M : VPVModel.{u}} (J : Board M) (w C r P : M.Num) (q : ℕ)
def reservedSet := row M (rows M w C (J.output w C r P q)) w M.zero
def paint (Y : M.Str) := reserve M w r (J.reservedSet w C r P q) Y
def negativeGraph (Y : M.Str) := graph M w r (J.paint w C r P q Y)

variable (hp : Bank.Params M C r P q) (hv : J.valid w) (hne : ¬J.empty w C r P q)
include hp hv hne

theorem reserve_bound : M.le (Count.total M (J.reservedSet w C r P q) w) r :=
  ((J.output_good w C r P q hp hv).1.2 M.zero ⟨M.b9 _,Ne.symm hne⟩).1

theorem color_error (Y : M.Str) (ht : total M w r Y)
    (hr : J.requests w C r P q (J.negativeGraph w C r P q Y)) :
    J.error w (q+1) (J.negativeGraph w C r P q Y) := by
  have hs := J.reserve_bound w C r P q hp hv hne
  have hg := total_reserve M w r _ Y hs ht
  apply J.negative w C r P q hp hv _ (Palette.simple M w r _) (no_clique M w r _ q hp.rank hg) hr
  exact ⟨M.zero,⟨M.b9 _,Ne.symm hne⟩,
    (clique_iff M w r _ _).mpr (rainbow_reserve M w r _ Y hs)⟩

end Board

namespace Description
variable (J : Description Γ) (W C r P : LFPNumTerm Γ) (q : ℕ) (Y : LFPStrTerm Γ)
def reserved := Link.rowTerm (Register.getTerm (.mul C W) (J.out W C r P q)) W .zero
def negativeGraph := Palette.graphTerm W r (Palette.reserveTerm W r (J.reserved W C r P q) Y)
variable (M : VPVModel.{u}) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp

theorem reserved_spec : (J.reserved W C r P q).eval E ρ =
    (J.read M ρ).reservedSet (W.eval E ρ) (C.eval E ρ) (r.eval E ρ) (P.eval E ρ) q := by
  rw [reserved,Link.rowTerm_spec,Register.get_spec,output_spec]
  rfl

theorem negative_spec : (J.negativeGraph W C r P q Y).eval E ρ =
    (J.read M ρ).negativeGraph (W.eval E ρ) (C.eval E ρ) (r.eval E ρ)
      (P.eval E ρ) q (Y.eval E ρ) := by
  rw [negativeGraph,Palette.graph_spec,Palette.reserve_spec,reserved_spec]
  rfl

end Description

end Internal
end FeasibleLowerBounds
