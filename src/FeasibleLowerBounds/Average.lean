module
public import FeasibleLowerBounds.Product

/-! The score averaged over the fixed palette. A request has at most one changing factor at each step. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

namespace Colors
open Small
variable (F G : M.Num → M.Num) (q : ℕ)

theorem congr (h : ∀ c, M.lt c (num M q) → F c = G c) : sum M F q = sum M G q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [sum,sum,h _ (succN M (num M q)),ih (fun i hi => h i (ltLe M hi (succN M _).1))]

theorem equal (x : M.Num) (h : ∀ c, M.lt c (num M q) → F c = x) :
    sum M F q = M.mul (num M q) x := (congr M F (fun _ => x) q h).trans (constant M x q)

theorem scale (a : M.Num) : sum M (fun c => M.mul a (F c)) q = M.mul a (sum M F q) := by
  induction q with
  | zero => exact (M.b5 _).symm
  | succ q ih => rw [sum,sum,ih,mulAdd]

theorem scaleR (a : M.Num) : sum M (fun c => M.mul (F c) a) q = M.mul (sum M F q) a := by
  rw [congr M _ (fun c => M.mul a (F c)) q (fun _ _ => mulComm M _ _),scale,mulComm]

theorem add : sum M (fun c => M.add (F c) (G c)) q = M.add (sum M F q) (sum M G q) := by
  induction q with
  | zero => exact (M.b3 _).symm
  | succ q ih =>
    rw [sum,sum,sum,ih,← addAssoc,swapAdd M (sum M F q),addAssoc]

theorem mono (h : ∀ c, M.lt c (num M q) → M.le (F c) (G c)) :
    M.le (sum M F q) (sum M G q) := by
  induction q with
  | zero => exact reflN _ _
  | succ q ih =>
    exact addMono M (ih (fun c hc => h c (ltLe M hc (succN M _).1))) (h _ (succN M _))

theorem choose (x : M.Num) (hp : M.lt M.zero (num M q)) (h : sum M F q = M.mul (num M q) x) :
    ∃ c, M.lt c (num M q) ∧ M.le (F c) x := by
  by_contra! hn
  cases q with
  | zero => exact ltZero M _ hp
  | succ q =>
    have he := mono M (fun _ => x) F q (fun c hc =>
      (Descent.notLe M (hn c (ltLe M hc (succN M _).1))).1)
    have hx := Descent.notLe M (hn _ (succN M (num M q)))
    have hs := leLt M (addMonoR M he x) (addStrictL M _ hx)
    rw [← constant M x (q+1)] at h
    exact hs.2 h.symm

theorem single {a : M.Num} (ha : M.lt a (num M q))
    (hf : ∀ c, M.lt c (num M q) → c ≠ a → F c = M.zero) :
    sum M F q = F a := by
  induction q with
  | zero => exact (ltZero M _ ha).elim
  | succ q ih =>
    rw [sum]
    have h := fun c (hc : M.lt c (num M q)) => hf c (ltLe M hc (succN M _).1)
    by_cases he : a = num M q
    · have heq := equal M F q M.zero (fun c hc => h c hc (he.symm ▸ hc.2))
      rw [heq,M.b5,zeroAdd,he]
    rw [ih ⟨(M.b11 _ _).mpr ha,he⟩ h,hf (num M q) (succN M (num M q)) (Ne.symm he),M.b3]

end Colors


namespace Product
open Partial
variable {M} {b Q n : M.Num}

theorem Fits.average (h : Fits M b Q n) (q : ℕ) (f : LFPNumTerm (.num :: Γ))
    (ρ : Context M Γ) (η : M.Num → Context M Γ) (affected : M.Num → Prop)
    (hf : ∀ i, M.lt i n → M.le (val M f ρ i) Q)
    (hg : ∀ c, M.lt c (Small.num M q) → ∀ i, M.lt i n → M.le (val M f (η c) i) Q)
    (hu : ∀ i j, M.lt i n → M.lt j n → affected i → affected j → i = j)
    (hs : ∀ i, M.lt i n → ¬affected i → ∀ c, M.lt c (Small.num M q) → val M f (η c) i = val M f ρ i)
    (ha : ∀ i, M.lt i n → Colors.sum M (fun c => val M f (η c) i) q =
      M.mul (Small.num M q) (val M f ρ i)) :
    Colors.sum M (fun c => value M f (η c) b n) q =
      M.mul (Small.num M q) (value M f ρ b n) := by
  have hd := (Colors.track M (fun c => value M f (η c) b) (fun _ => track _ _ _ _) q).eq
    ((Track.const (Small.num M q)).mul (track M f ρ b))
  refine Definable.upto M hd n ?_ ?_ n (reflN M _)
  · exact Colors.equal M _ q _ (fun _ _ => (zero _ _ _ _).trans (zero _ _ _ _).symm)
  intro i hi ih
  rw [h.exact f ρ hf hi]
  by_cases hx : affected i
  · have he (c : M.Num) (hc : M.lt c (Small.num M q)) :
        value M f (η c) b i = value M f ρ b i := by
      apply (h.restrict hi.1).congr f f _ _ (fun j hj => hg c hc j (ltLe M hj hi.1))
      intro j hj
      have hj' := ltLe M hj hi.1
      exact hs j hj' (fun hy => hj.2 (hu j i hj' hi hy hx)) c hc
    rw [Colors.congr M _ (fun c => M.mul (value M f ρ b i) (val M f (η c) i)) q
      (fun c hc => by rw [h.exact f _ (hg c hc) hi,he c hc]),Colors.scale,ha i hi,
      ← mulAssoc,← mulAssoc,mulComm M (value M f ρ b i)]
  rw [Colors.congr M _ (fun c => M.mul (value M f (η c) b i) (val M f ρ i)) q
    (fun c hc => by rw [h.exact f _ (hg c hc) hi,hs i hi hx c hc]),Colors.scaleR,ih,mulAssoc]

end Product


namespace Partial
variable (q : ℕ) (f : LFPNumTerm (.num :: Γ)) (ρ : Context M Γ) (η : M.Num → Context M Γ)
    (b n : M.Num)

theorem average (hf : ∀ i, M.le (val M f ρ i) b)
    (hg : ∀ c, M.lt c (Small.num M q) → ∀ i, M.le (val M f (η c) i) b)
    (ha : ∀ i, M.lt i n → Colors.sum M (fun c => val M f (η c) i) q =
      M.mul (Small.num M q) (val M f ρ i)) :
    Colors.sum M (fun c => sum M f (η c) b n) q =
      M.mul (Small.num M q) (sum M f ρ b n) := by
  have hd := (Colors.track M (fun c => sum M f (η c) b) (fun _ => track _ _ _ _) q).eq
    ((Track.const (Small.num M q)).mul (track M f ρ b))
  refine Definable.upto M hd n ?_ ?_ n (reflN M _)
  · exact Colors.equal M _ q _ (fun _ _ => (zero _ _ _ _).trans (zero _ _ _ _).symm)
  intro i hi ih
  rw [succ M f ρ b i hf,Colors.congr M _ (fun c => M.add (sum M f (η c) b i) (val M f (η c) i)) q
    (fun c hc => succ _ _ _ _ _ (hg c hc)),Colors.add,ih,ha i hi,mulAdd]

theorem term_le (hf : ∀ i, M.le (val M f ρ i) b) {i : M.Num} (hi : M.lt i n) :
    M.le (val M f ρ i) (sum M f ρ b n) := by
  have hd := ((Track.const i).lt Track.input).imp ((Track.const (val M f ρ i)).le (track M f ρ b))
  refine Definable.upto M hd n (fun h => (ltZero M _ h).elim) ?_ n (reflN M _) hi
  intro j _ ih hj
  rw [succ _ _ _ _ _ hf]
  by_cases he : i = j
  · rw [he,addComm]; exact M.b8 _ _
  exact M.le_trans (ih ⟨(M.b11 _ _).mpr hj,he⟩) (M.b8 _ _)

end Partial

end Internal
end FeasibleLowerBounds
