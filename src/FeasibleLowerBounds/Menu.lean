module
public import FeasibleLowerBounds.Support

/-! A single rectangular table of supports. The pattern attached to each request is encoded by its last coordinate. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Menu
open Link Digit

variable (M : VPVModel.{u}) (w r p n : M.Num) (q : ℕ) (T : M.Str)

def rowAt (a j : M.Num) := row M T w (coord M p a j)
def valid := ∀ a, M.lt a n → Demands.small M w r p (rowAt M w p T a)
def solved (Z : M.Str) := ∀ a, M.lt a n → Demands.met M w r p q Z (rowAt M w p T a)
def slots := M.mul n (Descent.pow M r q)
def alternative (x j : M.Num) := rowAt M w p T (div M n (Descent.pow M r q) x) j
def word (x : M.Num) := rem M n (Descent.pow M r q) x

theorem solve (Z : M.Str)
    (hc : ∀ x, M.lt x (slots M r n q) → ∃ j, M.lt j p ∧
      Pattern.realizes M w r q Z (word M r n q x) (alternative M w r p n q T x j)) :
    solved M w r p n q T Z := by
  intro a ha e he
  obtain ⟨j,hj,hz⟩ := hc _ (Raw.address M ha he)
  obtain ⟨hd,hr⟩ := Digit.decode M _ _ ha he
  rw [word,alternative,hd,hr] at hz
  exact ⟨j,hj,hz⟩

end Menu

namespace Description
open Link Digit

variable (J : Description Γ)

def subst (σ : Sub Γ Δ) : Description Δ :=
  ⟨σ.natT J.H,σ.strT J.tag,σ.strT J.L,σ.strT J.R,σ.strT J.leftOn,σ.strT J.leftSet,
    σ.strT J.rightOn,σ.strT J.rightSet⟩

theorem subst_spec {M : VPVModel.{u}} {ρ : Context M Γ} {η : Context M Δ}
    {σ : Sub Γ Δ} (h : σ.Matches M.toLFPInterp η ρ) :
    (J.subst σ).read M η = J.read M ρ := by
  simp only [subst,read,h.evalN,h.evalS]

variable (W C R p : LFPNumTerm Γ) (q : ℕ)

def groups := LFPNumTerm.mul J.H (.mul C C)

def fetch : LFPStrTerm (.num :: Γ) :=
  let σ : Sub Γ (.num :: Γ) := Sub.lift (fun v => .there v)
  let B := σ.natT (J.groups C)
  let H := σ.natT J.H
  let K := σ.natT (.mul C C)
  let z := σ.natT p
  let a := divTerm B z (.var .here)
  let j := remTerm B z (.var .here)
  (J.subst σ).supports (σ.natT W) (σ.natT C) (σ.natT R) z q (divTerm H K a) (remTerm H K a) j

def menu := Tabulate.term (J.fetch W C R p q) W (.mul (J.groups C) p)

variable (M : VPVModel.{u}) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "D" => J.read M ρ
local notation "w" => W.eval E ρ
local notation "m" => C.eval E ρ
local notation "r" => R.eval E ρ
local notation "z" => p.eval E ρ
local notation "H" => J.H.eval E ρ
local notation "B" => M.mul m m
local notation "n" => M.mul H B
local notation "T" => LFPStrTerm.eval E (J.menu W C R p q) ρ

theorem fetch_spec (a : M.Num) :
    (J.fetch W C R p q).eval E (ScopedEnv.cons a ρ) =
      (D).supports w m r z q (div M H B (div M n z a)) (rem M H B (div M n z a))
        (rem M n z a) := by
  have h : (Sub.lift (fun v => .there v) : Sub Γ (.num :: Γ)).Matches E
      (ScopedEnv.cons a ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  rw [fetch,supports_spec,subst_spec J h]
  simp only [Digit.div_spec,Digit.rem_spec,h.evalN]
  rfl

theorem row_spec {a j : M.Num} (ha : M.lt a n) (hj : M.lt j z) :
    Menu.rowAt M w z T a j = (D).supports w m r z q (div M H B a) (rem M H B a) j := by
  have h := J.fetch_spec W C R p q M ρ (coord M z a j)
  obtain ⟨hd,hr⟩ := Digit.decode M n z ha hj
  rw [hd,hr] at h
  rw [Menu.rowAt,menu,Tabulate.term_spec]
  refine (Tabulate.atRow _ M _ _ _ (Raw.address M ha hj) ?_).trans h
  rw [h,Board.supports,Demands.supports]
  split
  · exact M.compStr_len_le _ _ _
  rw [show M.len (Count.empty M) = M.zero from Partial.length_ones M .zero ScopedEnv.empty]
  exact M.b9 _


variable (hp : Bank.Params M (C.eval M.toLFPInterp ρ) (R.eval M.toLFPInterp ρ)
  (M.add (p.eval M.toLFPInterp ρ) (R.eval M.toLFPInterp ρ)) q)
  (hv : (J.valid W).Realize M.toLFPInterp ρ)
  (hne : ¬(J.empty W C R (.add p R) q).Realize M.toLFPInterp ρ)
include hp hv hne

theorem menu_valid : Menu.valid M w r z n T := by
  intro a ha
  obtain ⟨hg,_,_⟩ := Digit.split M H B a ha
  have hs := (D).small w m r z q hp ((J.valid_spec W M ρ).mp hv)
    (mt (J.empty_spec W C R (.add p R) q M ρ).mpr hne) hg (rem M H B a)
  constructor
  · intro j hj
    rw [row_spec J W C R p q M ρ ha hj]
    exact hs.1 j hj
  intro i j v hi hj
  rw [row_spec J W C R p q M ρ ha hi,row_spec J W C R p q M ρ ha hj]
  exact hs.2 i j v hi hj

theorem from_menu (Z : LFPStrTerm Γ) (ht : Palette.total M w r (Z.eval E ρ))
    (hc : Menu.solved M w r z n q T (Z.eval E ρ)) :
    let G := J.negativeGraph W C R (.add p R) q Z
    (D).error w (q+1) (G.eval E ρ) := by
  dsimp only
  rw [negative_spec]
  apply (D).from_patterns w m r z q hp ((J.valid_spec W M ρ).mp hv)
    (mt (J.empty_spec W C R (.add p R) q M ρ).mpr hne) _ ht
  intro g hg i hi e he
  have ha := Raw.address M (show M.lt g H from hg) hi
  obtain ⟨j,hj,hz⟩ := hc _ ha e he
  obtain ⟨hd,hr⟩ := Digit.decode M H B hg hi
  rw [row_spec J W C R p q M ρ ha hj,hd,hr] at hz
  exact ⟨j,hj,hz⟩

end Description

end Internal
end FeasibleLowerBounds
