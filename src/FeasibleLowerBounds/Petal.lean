module
public import FeasibleLowerBounds.Mask

/-! The internal greedy-petal step. A row index is computed by bounded minimization. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Petal
open Link
variable (M : VPVModel.{u})

def insertTest : OpenFormula [.num,.num,.num,.str] :=
  .or (.bit (.svar (.there (.there (.there .here)))) (.var .here))
    (.eqNum (.var .here) (.var (.there (.there .here))))

def extend (K : M.Str) (n v : M.Num) :=
  M.compStrVal (.var .here) insertTest
    (ScopedEnv.cons n (ScopedEnv.cons v (Count.on M K)))

theorem extend_iff (K : M.Str) (n v j : M.Num) :
    M.bit (extend M K n v) j ↔ M.lt j n ∧ (M.bit K j ∨ j = v) :=
  M.compStr_bit _ _ _ _

abbrev Args := [Sort2.num,.num,.str,.str,.str]

def usedTest : Sigma0BFormula (.num :: Args) :=
  let v := LFPNumTerm.var (Γ := .num :: .num :: Args) (.there .here)
  let n := LFPNumTerm.var (Γ := .num :: .num :: Args) (.there (.there .here))
  let D := LFPStrTerm.svar (Γ := .num :: .num :: Args)
    (.there (.there (.there (.there .here))))
  let K := LFPStrTerm.svar (Γ := .num :: .num :: Args)
    (.there (.there (.there (.there (.there .here)))))
  let T := LFPStrTerm.svar (Γ := .num :: .num :: Args)
    (.there (.there (.there (.there (.there (.there .here))))))
  .bEx (.var (.there (.there .here))) (.and (.bit D (.var .here))
    (.and (.not (.bit K v)) (.bit T (.add (.mul (.var .here) n) v))))

def usedTerm (T K D : LFPStrTerm Γ) (n N : LFPNumTerm Γ) : LFPStrTerm Γ :=
  .compStr (.var .here) usedTest.toOpen
    (.consNum n (.consNum N (.consStr D (.consStr K (.consStr T .nil)))))

def data (T K D : M.Str) (n N : M.Num) : Context M Args :=
  ScopedEnv.cons n (ScopedEnv.cons N (ScopedEnv.cons D (ScopedEnv.cons K (Count.on M T))))

variable (T K D : M.Str) (n N t : M.Num)

def used := M.compStrVal (.var .here) usedTest.toOpen (data M T K D n N)

theorem used_iff (v : M.Num) :
    M.bit (used M T K D n N) v ↔ M.lt v n ∧
      ∃ i, M.lt i N ∧ M.bit D i ∧ ¬ M.bit K v ∧ M.bit T (coord M n i v) := by
  rw [used,M.compStr_bit,M.realize_toOpen]
  rfl

def selected := ∀ i, M.lt i N → M.bit D i → fits M T n i t K

theorem used_le (hs : selected M T K D n N t) :
    M.le (Count.total M (used M T K D n N) n) (M.mul t (Count.total M D N)) := by
  apply Mask.coverCols M T D _ n N t
  · intro i hi hd
    rw [← (hs i hi hd).1]
    apply Count.mono M
    intro v hv he
    exact (entry M T n i v).mpr ⟨hv,((Mask.row_iff M T D _ n N hi hv).mp he).2.2⟩
  · intro v _ hw
    obtain ⟨_,i,hi,hd,_,he⟩ := (used_iff M T K D n N v).mp hw
    exact ⟨i,hi,hd,he⟩

def touches (i : M.Num) :=
  ∃ v, M.lt v n ∧ M.bit (used M T K D n N) v ∧ M.bit T (coord M n i v)

def maximal (B : M.Num) :=
  ∀ v, M.lt v n → ¬ M.bit K v → M.le (count M T N n t (extend M K n v)) B

theorem blocked_le (B : M.Num) (hmax : maximal M T K n N t B)
    (h : ∀ i, M.lt i N → fits M T n i t K → touches M T K D n N i) :
    M.le (count M T N n t K) (M.mul B (Count.total M (used M T K D n N) n)) := by
  apply Mask.coverRows M T (flags M T N n t K) (used M T K D n N) n N B
  · intro v hv hw
    obtain ⟨_,_,_,_,hk,_⟩ := (used_iff M T K D n N v).mp hw
    apply M.le_trans _ (hmax v hv hk)
    apply Count.mono M
    intro i hi he
    obtain ⟨hl,_,hb⟩ := (Mask.col_iff M _ _ _ n N hi hv).mp he
    obtain ⟨_,ht,hu⟩ := (matches_iff M T N n t K i).mp hl
    apply (matches_iff M T N n t _ i).mpr
    refine ⟨hi,ht,?_⟩
    intro j hj he'
    rcases ((extend_iff M K n v j).mp he').2 with hm|rfl
    · exact hu _ hj hm
    · exact hb
  · intro i hi hf
    exact h _ hi ((matches_iff M T N n t K i).mp hf).2


theorem avoid (B r P : M.Num) (ht : M.le t r) (hs : selected M T K D n N t)
    (hj : M.lt (Count.total M D N) P)
    (hmax : maximal M T K n N t B) (hv : M.lt (M.mul B (M.mul r P)) (count M T N n t K)) :
    ∃ i, M.lt i N ∧ fits M T n i t K ∧ ¬ touches M T K D n N i := by
  by_contra! hn
  have h := blocked_le M T K D n N t B hmax hn
  have hu := M.le_trans (used_le M T K D n N t hs)
    (M.le_trans (mulMonoR M ht _) (mulMonoL M r hj.1))
  exact hv.2 (M.b7 _ _ hv.1 (M.le_trans h (mulMonoL M B hu)))

theorem outside {i : M.Num} (hi : M.lt i N) (hf : fits M T n i t K)
    (gap : M.lt (Count.total M K n) t) (ha : ¬touches M T K D n N i) :
    ¬M.bit D i := by
  intro hd
  have h : M.le (width M T n i) (Count.total M K n) := by
    apply Count.mono M
    intro v hv hm
    by_contra hk
    have he := ((entry M T n i v).mp hm).2
    exact ha ⟨v,hv,(used_iff M T K D n N v).mpr ⟨hv,i,hi,hd,hk,he⟩,he⟩
  rw [hf.1] at h
  exact gap.2 (M.b7 _ _ gap.1 h)


/-- The search arguments are the column count, row count, available row
flags, used vertex flags and the original incidence table. -/
def freeTest : Sigma0BFormula (.num :: Args) :=
  let v := LFPNumTerm.var (Γ := .num :: .num :: Args) .here
  let i := LFPNumTerm.var (Γ := .num :: .num :: Args) (.there .here)
  let w := LFPNumTerm.var (Γ := .num :: .num :: Args) (.there (.there .here))
  let W := LFPStrTerm.svar (Γ := .num :: .num :: Args)
    (.there (.there (.there (.there (.there .here)))))
  let X := LFPStrTerm.svar (Γ := .num :: .num :: Args)
    (.there (.there (.there (.there (.there (.there .here))))))
  .and (.bit (.svar (.there (.there (.there .here)))) (.var .here))
    (.bAll (.var (.there .here)) (.imp (.bit W v)
      (.not (.bit X (.add (.mul i w) v)))))

def firstFree := M.minNumVal (.var (.there .here)) freeTest.toOpen
  (data M T (used M T K D n N) (flags M T N n t K) n N)

def chooseTerm (X U S : LFPStrTerm Γ) (w h k : LFPNumTerm Γ) : LFPNumTerm Γ :=
  .minNum (.var (.there .here)) freeTest.toOpen
    (.consNum w (.consNum h (.consStr (flagTerm X h w k U)
      (.consStr (usedTerm X U S w h) (.consStr X .nil)))))

theorem chooseTerm_spec (X U S : LFPStrTerm Γ) (w h k : LFPNumTerm Γ) (ρ : Context M Γ) :
    (chooseTerm X U S w h k).eval M.toLFPInterp ρ =
      firstFree M (X.eval M.toLFPInterp ρ) (U.eval M.toLFPInterp ρ) (S.eval M.toLFPInterp ρ)
        (w.eval M.toLFPInterp ρ) (h.eval M.toLFPInterp ρ) (k.eval M.toLFPInterp ρ) := rfl

def free (i : M.Num) :=
  M.lt i N ∧ fits M T n i t K ∧ ¬ touches M T K D n N i

theorem free_iff (i : M.Num) :
    freeTest.toOpen.Realize M.toLFPInterp (ScopedEnv.cons i
      (data M T (used M T K D n N) (flags M T N n t K) n N)) ↔ free M T K D n N t i := by
  rw [M.realize_toOpen]
  change (M.bit (flags M T N n t K) i ∧ ∀ v, M.lt v n →
    M.bit (used M T K D n N) v → ¬ M.bit T (coord M n i v)) ↔ _
  simp only [matches_iff,free,touches,not_exists,not_and,and_assoc]

theorem first_spec (hex : ∃ i, free M T K D n N t i) :
    let i := firstFree M T K D n N t
    free M T K D n N t i ∧ ∀ j, M.lt j i → ¬free M T K D n N t j := by
  let ρ := data M T (used M T K D n N) (flags M T N n t K) n N
  let h : L2NumTerm Args := .var (.there .here)
  have hmin (j) (hj : M.lt j (firstFree M T K D n N t)) : ¬free M T K D n N t j :=
    fun hh => M.minNum_minimal h freeTest.toOpen ρ j hj
      ((free_iff M T K D n N t j).mpr hh)
  have hlt : M.lt (firstFree M T K D n N t) N := by
    refine ⟨M.minNum_le h freeTest.toOpen ρ,fun he => ?_⟩
    obtain ⟨j,hj⟩ := hex
    exact hmin j (by rw [he]; exact hj.1) hj
  exact ⟨(free_iff M T K D n N t _).mp (M.minNum_sat h freeTest.toOpen ρ hlt),hmin⟩

theorem next (B r P : M.Num) (ht : M.le t r) (hs : selected M T K D n N t)
    (hj : M.lt (Count.total M D N) P) (gap : M.lt (Count.total M K n) t)
    (hmax : maximal M T K n N t B) (hv : M.lt (M.mul B (M.mul r P)) (count M T N n t K)) :
    let i := firstFree M T K D n N t
    M.lt i N ∧ fits M T n i t K ∧ ¬M.bit D i ∧
      ∀ j, M.lt j N → M.bit D j → ∀ v, M.lt v n → ¬M.bit K v →
        M.bit T (coord M n j v) → ¬M.bit T (coord M n i v) := by
  obtain ⟨⟨hi,hf,ha⟩,_⟩ := first_spec M T K D n N t
    (avoid M T K D n N t B r P ht hs hj hmax hv)
  refine ⟨hi,hf,outside M T K D n N t hi hf gap ha,?_⟩
  intro j hN hd v hv hk hT he
  exact ha ⟨v,hv,(used_iff M T K D n N v).mpr ⟨hv,j,hN,hd,hk,hT⟩,he⟩

end Petal

end Internal
end FeasibleLowerBounds
