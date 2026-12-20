module
public import FeasibleLowerBounds.Append

/-! A VPV table scan. In the final table, each row satisfies the update equation evaluated on that same table, provided the update accesses only earlier rows. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace History
open Link

abbrev Stage (Γ : List Sort2) := Sort2.num :: .str :: Γ
def dropWidth : Sub (Stage Γ) (Stage (.num :: Γ)) :=
  Sub.pushN (.var .here) (Sub.pushS (.svar (.there .here))
    (Sub.lift (fun v => .there (.there (.there v)))))

variable (f : LFPStrTerm (Stage Γ))

def loop : Loop (.num :: Γ) where
  init := Partial.ones .zero
  step := Append.term (.var (.there (.there .here))) (.var .here)
    (.svar (.there .here)) (dropWidth.strT f)
  cap := .mul (.add (.var .here) .one) (.var (.there .here))

def term (w n : LFPNumTerm Δ) (σ : Sub Γ Δ) :=
  (loop f).state n (σ.pushN w)

variable (M : VPVModel.{u}) (ρ : Context M Γ) (w : M.Num)

def compute (i : M.Num) (T : M.Str) :=
  f.eval M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons T ρ))

def run (n : M.Num) := (loop f).value M (ScopedEnv.cons w ρ) n

theorem term_spec (W N : LFPNumTerm Δ) (σ : Sub Γ Δ) (η : Context M Δ)
    (hs : σ.Matches M.toLFPInterp η ρ) :
    (term f W N σ).eval M.toLFPInterp η =
      run f M ρ (W.eval M.toLFPInterp η) (N.eval M.toLFPInterp η) := by
  simp only [term,Loop.state,LFPStrTerm.eval,(hs.pushN W).tuple]
  rfl

theorem update (i : M.Num) (T : M.Str) :
    (loop f).update M (ScopedEnv.cons w ρ) i T = Append.write M w i T (compute f M ρ i T) := by
  have hh : (Sub.lift (fun v => .there (.there (.there v))) : Sub Γ (Stage (.num :: Γ))).Matches
      M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons T (ScopedEnv.cons w ρ))) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  have hs : dropWidth.Matches M.toLFPInterp (ScopedEnv.cons i (ScopedEnv.cons T (ScopedEnv.cons w ρ)))
      (ScopedEnv.cons i (ScopedEnv.cons T ρ)) :=
    (hh.pushS (.svar (.there .here))).pushN (.var .here)
  simp only [Loop.update,loop,Append.term_spec,hs.evalS]
  rfl

theorem next (i : M.Num) :
    run f M ρ w (M.add i M.one) =
    Append.write M w i (run f M ρ w i) (compute f M ρ i (run f M ρ w i)) := by
  rw [← update]
  apply (loop f).transition M
  rw [update]
  exact Append.length _ _ _ _ _

theorem length (n : M.Num) : M.le (M.len (run f M ρ w n)) (M.mul n w) := by
  by_cases hn : n = M.zero
  · rw [hn,run,Loop.base,zeroMul]
    exact M.compStr_len_le _ _ _
  have hi := M.b12'' _ hn
  rw [← hi,next]
  exact Append.length _ _ _ _ _

def current (f : LFPStrTerm (Stage Γ)) : LFPStrTerm (.num :: .num :: .str :: .num :: Γ) :=
  (loop f).state (.var .here) (Sub.lift (fun v => .there (.there (.there v))))

def invariant (f : LFPStrTerm (Stage Γ)) : OpenFormula (.num :: .num :: .str :: .num :: Γ) :=
  let i := LFPNumTerm.var (Γ := .num :: .num :: .str :: .num :: Γ) (.there .here)
  let w := LFPNumTerm.var (Γ := .num :: .num :: .str :: .num :: Γ) (.there (.there (.there .here)))
  .imp (.not (.leNum (.var .here) i))
    (.eqStr (rowTerm (current f) w i) (.svar (.there (.there .here))))

theorem invariant_iff (i : M.Num) (V : M.Str) (j : M.Num) :
    (invariant f).Realize M.toLFPInterp
      (ScopedEnv.cons j (ScopedEnv.cons i (ScopedEnv.cons V (ScopedEnv.cons w ρ)))) ↔
    (M.lt i j → row M (run f M ρ w j) w i = V) := by
  have he : (Sub.lift (fun v => .there (.there (.there v))) :
      Sub (.num :: Γ) (.num :: .num :: .str :: .num :: Γ)).Matches M.toLFPInterp
      (ScopedEnv.cons j (ScopedEnv.cons i (ScopedEnv.cons V (ScopedEnv.cons w ρ))))
      (ScopedEnv.cons w ρ) := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [invariant,OpenFormula.Realize,rowTerm_spec,current,Loop.state,LFPStrTerm.eval,he.tuple]
  exact imp_congr ⟨Descent.notLe M,fun h hl => h.2 (M.b7 _ _ h.1 hl)⟩ Iff.rfl


theorem stable {i j : M.Num} (hi : M.lt i j) :
    row M (run f M ρ w j) w i = row M (run f M ρ w (M.add i M.one)) w i := by
  let V := row M (run f M ρ w (M.add i M.one)) w i
  have he := invariant_iff f M ρ w i V
  refine (he j).mp (M.open_ind (invariant f)
    (ScopedEnv.cons i (ScopedEnv.cons V (ScopedEnv.cons w ρ))) ?_ ?_ j) hi
  · exact (he _).mpr fun h => (ltZero M _ h).elim
  intro k ih
  apply (he _).mpr
  intro hk
  by_cases h : i = k
  · subst k; rfl
  have hl : M.lt i k := ⟨(M.b11 _ _).mpr hk,h⟩
  rw [next,Append.prior M w k _ _ hl]
  exact (he k).mp ih hl

def localAt (i : M.Num) :=
  ∀ U V, (∀ j, M.lt j i → row M U w j = row M V w j) →
    compute f M ρ i U = compute f M ρ i V

theorem equation {i n : M.Num} (hi : M.lt i n) (h : localAt f M ρ w i) :
    let T := run f M ρ w n
    row M T w i = Register.get M w (compute f M ρ i T) := by
  have he : compute f M ρ i (run f M ρ w i) = compute f M ρ i (run f M ρ w n) := by
    apply h
    intro j hj
    exact (stable f M ρ w hj).trans (stable f M ρ w (ltLe M hj hi.1)).symm
  dsimp only
  rw [stable f M ρ w hi,next,Append.last,he]

theorem exact_row {i n : M.Num} (hi : M.lt i n) (h : localAt f M ρ w i)
    (hf : M.le (M.len (compute f M ρ i (run f M ρ w n))) w) :
    row M (run f M ρ w n) w i = compute f M ρ i (run f M ρ w n) := by
  rw [equation f M ρ w hi h]
  apply M.str_ext
  intro j
  exact (M.compStr_bit _ _ _ _).trans (and_iff_right_of_imp fun hb => ltLe M (M.l1 _ _ hb) hf)

end History

end Internal
end FeasibleLowerBounds
