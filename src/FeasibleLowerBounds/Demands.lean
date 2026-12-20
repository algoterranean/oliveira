module
public import FeasibleLowerBounds.ExtendColor

/-! Each compression slot yields a disjoint list of small supports. Padding and frozen steps give empty supports. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Demands
open Reduce Layer Layers Family
variable (M : VPVModel.{u}) (w r p : M.Num) (q : ℕ)

def small (F : M.Num → M.Str) :=
  (∀ j, M.lt j p → M.le (Count.total M (F j) w) r) ∧
  ∀ i j v, M.lt i p → M.lt j p → M.bit (F i) v → M.bit (F j) v → i = j

def met (Y : M.Str) (F : M.Num → M.Str) :=
  ∀ e, M.lt e (Descent.pow M r q) → ∃ j, M.lt j p ∧ Pattern.realizes M w r q Y e (F j)

variable (T : M.Str) (N : M.Num) (S : M.Str) (i : M.Num)
local notation "P" => M.add p r
local notation "X" => state M T w N r P q i
local notation "A" => Reduce.rows M w N X
local notation "m" => h M w N X
local notation "K" => U M A w m r P q
local notation "B" => D M A w m r P q

def active := M.lt i N ∧ ¬done M w N r P q X

open Classical in
noncomputable def supports (j : M.Num) : M.Str :=
  if active M w r p q T N i then Clean.petal M w m A K B S j else Count.empty M

variable (he : r = Small.num M q) (hp : M.lt M.one (M.add p r))
  (ht : regular M T w N r) (hl : M.le (M.len T) (M.mul N w))
  (hs : M.le (Count.total M S w) r)

include he hp ht hl in
theorem selected (ha : active M w r p q T N i) :
    ∃ t, M.le t r ∧ Selection.good M A K w m t P B := by
  have hv := Reduce.invariant M T w N r P q he hp ht hl i
  obtain ⟨t,htr,_,hg,_⟩ := Layers.extract M A w m r P q he hv.2.2.1.1 ha.2
  exact ⟨t,htr,hg⟩

include he hp ht hl hs in
theorem valid : small M w r p (supports M w r p q T N S i) := by
  by_cases ha : active M w r p q T N i
  · obtain ⟨t,htr,hg⟩ := selected M w r p q T N i he hp ht hl ha
    simp only [small,supports,ite_eq_left ha]
    refine ⟨fun j hj => ?_,fun _ _ _ hi hj => Clean.disjoint M w m A K B S hs hg hi hj⟩
    rw [← Clean.width M w m A K B S hs hg hj] at htr
    rw [addComm M] at htr
    exact M.le_trans (M.b8 _ _) htr
  simp only [small,supports,ite_eq_right ha]
  refine ⟨fun j _ => ?_,fun _ _ v _ _ hv => False.elim (Count.empty_bits M v hv)⟩
  rw [Count.no_hits M (fun i _ => Count.empty_bits M i)]
  exact M.b9 _

include he hp ht hl hs in
theorem requests (hr : M.lt M.zero r) (Y : M.Str)
    (hc : ∀ a, M.lt a N → met M w r p q Y (supports M w r p q T N S a)) :
    Simulation.requests M w (Palette.graph M w r (Palette.reserve M w r S Y)) T N r P q := by
  intro a ha
  dsimp only
  intro hx hu
  have h : active M w r p q T N a := ⟨ha,hx⟩
  obtain ⟨t,htr,hg⟩ := selected M w r p q T N a he hp ht hl h
  have hc' := hc a ha
  simp only [met,supports,ite_eq_left h] at hc'
  exact Clean.extend M w _ r p q _ _ _ S Y he hr hs htr hg hc' hu

end Demands


namespace Board
open GateScan
variable {M : VPVModel.{u}} (J : Board M) (w C r p : M.Num) (q : ℕ)
local notation "P" => M.add p r
local notation "X" => J.first w C
local notation "Y" => J.second w C
local notation "A" => lhs M w C r P q J.D X Y
local notation "B" => rhs M w C r P q J.D X Y
local notation "S" => J.reservedSet w C r P q

noncomputable def supports (g : M.Num) :=
  Demands.supports M w r p q (Combine.raw M w C r P (J.D.op g) (A g) (B g))
    (Combine.size M w C r P (J.D.op g) (A g) (B g)) S

variable (hp : Bank.Params M C r (M.add p r) q) (hv : J.valid w)
  (hne : ¬ J.empty w C r (M.add p r) q)
include hp hv hne

theorem small {g : M.Num} (hg : M.lt g J.D.H) (i : M.Num) :
    Demands.small M w r p (J.supports w C r p q g i) := by
  have hsrc := J.sources w C r P q hp hv
  obtain ⟨ha,hb⟩ := records M w C r P q J.D X Y hp hsrc hg
  exact Demands.valid M w r p q _ _ S i hp.rank hp.demand
    (Combine.regular M w C r P q (J.D.op g) (A g) (B g) ha hb)
    (Combine.length M w C r P _ _ _) (J.reserve_bound w C r P q hp hv hne)

theorem from_patterns (Z : M.Str) (ht : Palette.total M w r Z)
    (hc : ∀ g, M.lt g J.D.H → ∀ i, M.lt i (M.mul C C) →
      Demands.met M w r p q Z (J.supports w C r p q g i)) :
    J.error w (q+1) (J.negativeGraph w C r P q Z) := by
  apply J.color_error w C r P q hp hv hne Z ht
  intro g hg
  have hsrc := J.sources w C r P q hp hv
  obtain ⟨ha,hb⟩ := records M w C r P q J.D X Y hp hsrc hg
  have hr := ltLe M (Signal.zero_lt M) (M.le_trans (M.b8 _ _) hp.rank_min)
  apply Demands.requests M w r p q _ _ S hp.rank hp.demand
    (Combine.regular M w C r P q (J.D.op g) (A g) (B g) ha hb)
    (Combine.length M w C r P _ _ _) (J.reserve_bound w C r P q hp hv hne) hr Z
  intro i hi
  exact hc g hg i (ltLe M hi (Combine.slots M w C r P q _ _ _ hp))

end Board

end Internal
end FeasibleLowerBounds
