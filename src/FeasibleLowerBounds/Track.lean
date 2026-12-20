module
public import FeasibleLowerBounds.Menu

/-! Combine term representations with independent parameters. This permits open induction on sums of a fixed standard number of variable-length scans. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})
local notation "E" => M.toLFPInterp

namespace Sub

def after (σ : Sub Γ Δ) (τ : Sub Δ Θ) : Sub Γ Θ :=
  ⟨fun i => τ.natT (σ.num i),fun i => τ.strT (σ.str i)⟩

theorem Matches.after {σ : Sub Γ Δ} {τ : Sub Δ Θ}
    {ρ : Context M Γ} {η : Context M Δ} {ξ : Context M Θ}
    (h : σ.Matches M.toLFPInterp η ρ) (k : τ.Matches M.toLFPInterp ξ η) :
    (σ.after τ).Matches E ξ ρ :=
  ⟨fun i => (k.evalN _).trans (h.n i),fun i => (k.evalS _).trans (h.s i)⟩

theorem together (ρ : Context M Γ) (η : Context M Δ) :
    ∃ Θ, ∃ ξ : Context M Θ, ∃ σ : Sub Γ Θ, ∃ τ : Sub Δ Θ,
      σ.Matches E ξ ρ ∧ τ.Matches E ξ η := by
  induction Γ with
  | nil =>
    exact ⟨Δ,η,Sub.empty,Sub.lift (fun v => v),⟨(fun i => nomatch i),(fun i => nomatch i)⟩,
      ⟨fun _ => rfl,fun _ => rfl⟩⟩
  | cons s Γ ih =>
    let ρ' : Context M Γ := ⟨fun i => ρ (.there i)⟩
    obtain ⟨Θ,ξ,σ,τ,h,k⟩ := ih ρ'
    let θ : Sub Θ (s :: Θ) := Sub.lift (fun v => .there v)
    let μ : Context M (s :: Θ) := ScopedEnv.cons (ρ .here) ξ
    have hm : θ.Matches E μ ξ := ⟨fun _ => rfl,fun _ => rfl⟩
    have hs := Matches.after M h hm
    have ht := Matches.after M k hm
    cases s
    · refine ⟨_,μ,Sub.pushN (.var .here) (σ.after θ),_,?_,ht⟩
      constructor
      · intro i
        cases i with
        | here => rfl
        | there j => exact hs.n j
      · intro i
        cases i with
        | there j => exact hs.s j
    · refine ⟨_,μ,Sub.pushS (.svar .here) (σ.after θ),_,?_,ht⟩
      constructor
      · intro i
        cases i with
        | there j => exact hs.n j
      · intro i
        cases i with
        | here => rfl
        | there j => exact hs.s j

def keep (σ : Sub Γ Δ) : Sub (.num :: Γ) (.num :: Δ) :=
  Sub.pushN (.var .here) (σ.after (Sub.lift (fun v => .there v)))

theorem Matches.keep {σ : Sub Γ Δ} {ρ : Context M Γ} {η : Context M Δ}
    (h : σ.Matches M.toLFPInterp η ρ) (a : M.Num) :
    σ.keep.Matches E (ScopedEnv.cons a η) (ScopedEnv.cons a ρ) := by
  have ht : (Sub.lift (fun v => .there v) : Sub Δ (.num :: Δ)).Matches E
      (ScopedEnv.cons a η) η := ⟨fun _ => rfl,fun _ => rfl⟩
  exact (Matches.after M h ht).pushN (.var .here)

end Sub

def Track (f : M.Num → M.Num) :=
  ∃ Γ, ∃ ρ : Context M Γ, ∃ t : LFPNumTerm (.num :: Γ),
    ∀ i : M.Num, t.eval M.toLFPInterp (ScopedEnv.cons i ρ) = f i

theorem Definable.upto {A : M.Num → Prop} (ha : Definable M A) (n : M.Num)
    (hb : A M.zero) (hs : ∀ i, M.lt i n → A i → A (M.add i M.one)) :
    ∀ i, M.le i n → A i := by
  obtain ⟨Γ,ρ,φ,h⟩ := ha
  intro i hi
  exact (h _).mp (Internal.upto M φ ρ i ((h _).mpr hb)
    fun j hj ih => (h _).mpr (hs j (ltLe M hj hi) ((h _).mp ih)))

namespace Track
variable {M} {f g : M.Num → M.Num}
theorem input : Track M (fun i => i) :=
  ⟨[],ScopedEnv.empty,.var .here,fun _ => rfl⟩

theorem const (c : M.Num) : Track M (fun _ => c) :=
  ⟨_,num1 M c,.var (.there .here),fun _ => rfl⟩

theorem pair (hf : Track M f) (hg : Track M g) :
    ∃ Γ, ∃ ρ : Context M Γ, ∃ s t : LFPNumTerm (.num :: Γ),
      (∀ i : M.Num, s.eval E (ScopedEnv.cons i ρ) = f i) ∧
      (∀ i : M.Num, t.eval E (ScopedEnv.cons i ρ) = g i) := by
  obtain ⟨_,ρ,s,h⟩ := hf
  obtain ⟨_,η,t,k⟩ := hg
  obtain ⟨_,ξ,σ,τ,a,b⟩ := Sub.together M ρ η
  exact ⟨_,ξ,σ.keep.natT s,τ.keep.natT t,
    fun i => ((Sub.Matches.keep M a i).evalN _).trans (h i),
    fun i => ((Sub.Matches.keep M b i).evalN _).trans (k i)⟩


theorem comp (hf : Track M f) (hg : Track M g) : Track M (fun i => f (g i)) := by
  obtain ⟨_,ρ,s,h⟩ := hf
  obtain ⟨_,η,t,k⟩ := hg
  obtain ⟨Γ,ξ,σ,τ,a,b⟩ := Sub.together M ρ η
  let π : Sub Γ (.num :: Γ) := Sub.lift (fun v => .there v)
  refine ⟨_,ξ,(Sub.pushN (τ.keep.natT t) (σ.after π)).natT s,fun i => ?_⟩
  have hπ : π.Matches E (ScopedEnv.cons i ξ) ξ := ⟨fun _ => rfl,fun _ => rfl⟩
  refine (((Sub.Matches.after M a hπ).pushN _).evalN s).trans ((h _).trans ?_)
  exact congrArg f (((Sub.Matches.keep M b i).evalN _).trans (k i))

theorem add (hf : Track M f) (hg : Track M g) :
    Track M (fun i => M.add (f i) (g i)) := by
  obtain ⟨_,ρ,s,t,h,k⟩ := hf.pair hg
  refine ⟨_,ρ,.add s t,fun i => ?_⟩
  dsimp only
  rw [← h i,← k i]
  rfl

theorem mul (hf : Track M f) (hg : Track M g) :
    Track M (fun i => M.mul (f i) (g i)) := by
  obtain ⟨_,ρ,s,t,h,k⟩ := hf.pair hg
  refine ⟨_,ρ,.mul s t,fun i => ?_⟩
  dsimp only
  rw [← h i,← k i]
  rfl

theorem le (hf : Track M f) (hg : Track M g) :
    Definable M (fun i => M.le (f i) (g i)) := by
  obtain ⟨_,ρ,s,t,h,k⟩ := hf.pair hg
  refine ⟨_,ρ,.leNum s t,fun i => ?_⟩
  dsimp only
  rw [← h i,← k i]
  rfl

theorem eq (hf : Track M f) (hg : Track M g) :
    Definable M (fun i => f i = g i) := by
  obtain ⟨_,ρ,s,t,h,k⟩ := hf.pair hg
  refine ⟨_,ρ,.eqNum s t,fun i => ?_⟩
  dsimp only
  rw [← h i,← k i]
  rfl

theorem lt (hf : Track M f) (hg : Track M g) :
    Definable M (fun i => M.lt (f i) (g i)) := by
  obtain ⟨_,ρ,s,t,h,k⟩ := hf.pair hg
  refine ⟨_,ρ,.leNum (.add s .one) t,fun i => ?_⟩
  dsimp only
  rw [← h i,← k i]
  exact succ_le M

end Track


namespace Definable
variable {M} {A B : M.Num → Prop}

theorem imp (ha : Definable M A) (hb : Definable M B) :
    Definable M (fun i => A i → B i) := by
  obtain ⟨_,ρ,s,h⟩ := ha
  obtain ⟨_,η,t,k⟩ := hb
  obtain ⟨_,ξ,σ,τ,a,b⟩ := Sub.together M ρ η
  exact ⟨_,ξ,.imp (σ.keep.propT s) (τ.keep.propT t),
    fun i => imp_congr (((Sub.Matches.keep M a i).realize _).trans (h i))
      (((Sub.Matches.keep M b i).realize _).trans (k i))⟩

theorem and (ha : Definable M A) (hb : Definable M B) :
    Definable M (fun i => A i ∧ B i) := by
  obtain ⟨_,ρ,s,h⟩ := ha
  obtain ⟨_,η,t,k⟩ := hb
  obtain ⟨_,ξ,σ,τ,a,b⟩ := Sub.together M ρ η
  exact ⟨_,ξ,.and (σ.keep.propT s) (τ.keep.propT t),
    fun i => and_congr (((Sub.Matches.keep M a i).realize _).trans (h i))
      (((Sub.Matches.keep M b i).realize _).trans (k i))⟩

end Definable

namespace Colors
open Small
def sum (F : M.Num → M.Num) : ℕ → M.Num
  | 0 => M.zero
  | q+1 => M.add (sum F q) (F (num M q))

theorem track (F : M.Num → M.Num → M.Num) (h : ∀ c, Track M (F c)) (q : ℕ) :
    Track M (fun i => sum M (fun c => F c i) q) := by
  induction q with
  | zero => exact Track.const _
  | succ q ih => exact ih.add (h _)

theorem constant (x : M.Num) (q : ℕ) :
    sum M (fun _ => x) q = M.mul (num M q) x := by
  induction q with
  | zero => exact (zeroMul M _).symm
  | succ q ih => rw [sum,ih,Small.succ,succMul]
end Colors

end Internal
end FeasibleLowerBounds
