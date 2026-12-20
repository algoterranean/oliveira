module
public import FeasibleLowerBounds.ParityExtraction

/-! The internal two-sign incidence bound for signed link compression. Literal indices use low-bit polarity. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Incidence
open Link Petal
variable (w : M.Num)

def varOf (v : M.Num) := Digit.div M w (num M 2) v

theorem pair {X : M.Str} (a b : M.Num)
    (h : ∀ v, M.lt v w → M.bit X v → v = a ∨ v = b) :
    M.le (Count.total M X w) (num M 2) := by
  by_cases ha : M.lt a w
  · let A := extend M (Flip.minus M w X X) w a
    let Y := Flip.minus M w X A
    have hy (i) : M.bit Y i ↔ M.lt i w ∧ M.bit X i ∧ i ≠ a := by
      simp only [Y,A,Flip.minus_iff,extend_iff]
      tauto
    have hc := Count.singleton M Y w (by
      intro i hi hx j hj hz
      obtain ⟨_,h₁,h₂⟩ := (hy i).mp hx
      obtain ⟨_,h₃,h₄⟩ := (hy j).mp hz
      exact ((h i hi h₁).resolve_left h₂).trans ((h j hj h₃).resolve_left h₄).symm)
    have hsub : M.le (Count.total M X w) (Count.total M (extend M Y w a) w) := by
      apply Count.mono
      intro v hv hx
      rw [extend_iff,hy]
      by_cases he : v = a <;> simp [he,hv,hx,ha]
    rw [Count.extend M ha (by simp [hy])] at hsub
    rw [Small.succ,Small.one]
    exact M.le_trans hsub (addMono M hc (reflN M _))
  have he (v) (hv : M.lt v w) (hx : M.bit X v) : v = b :=
    (h v hv hx).resolve_left fun eq => ha (eq ▸ hv)
  exact M.le_trans (Count.singleton M X w fun i hi hx j hj hy =>
    (he i hi hx).trans (he j hj hy).symm) (numPos M (by decide))

theorem two {X : M.Str} (k : M.Num)
    (h : ∀ v, M.lt v w → M.bit X v → varOf M w v = k) :
    M.le (Count.total M X w) (num M 2) := by
  apply pair M w (coord M (num M 2) k (num M 0)) (coord M (num M 2) k (num M 1))
  intro v hv hx
  have he := ltLe M hv (show M.le w (M.mul w (num M 2)) by
    rw [mulComm]; exact mulLower M (numPos M (by decide)) _)
  obtain ⟨_,hr,he⟩ := Digit.split M w (num M 2) v he
  obtain ⟨j,hj,hv'⟩ := Small.below M hr.1
  have hn : j ≠ 2 := fun e => hr.2 (e ▸ hv')
  rw [show Digit.div M w (num M 2) v = k from h v hv hx,hv'] at he
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact .inl he.symm
  exact .inr he.symm

def related : Sigma0BFormula (Matrix.Cell [.num]) :=
  let n := LFPNumTerm.var (.there (.there .here))
  .eqNum (Digit.divTerm n (literal 2) (.var .here))
    (Digit.divTerm n (literal 2) (.var (.there .here)))

def env : Context M [.num] := ScopedEnv.cons w ScopedEnv.empty
def table := Matrix.make M related (env M w) w w

theorem table_iff {i v : M.Num} (hi : M.lt i w) (hv : M.lt v w) :
    M.bit (table M w) (coord M w i v) ↔ varOf M w v = varOf M w i := by
  rw [table,Matrix.at_cell M _ _ _ _ hi hv]
  simp only [related,Sigma0BFormula.Realize,Digit.div_spec,literal_spec]
  rfl

abbrev Params := [Sort2.num,.str,.str]

def flag : Sigma0BFormula (.num :: Params) :=
  let n := LFPNumTerm.var (Γ := .num :: .num :: Params) (.there (.there .here))
  .and (.not (.bit (.svar (.there (.there (.there .here)))) (.var .here)))
    (.bEx (.var (.there .here)) (.and (.bit (.svar (.there (.there (.there .here)))) (.var .here))
      (.eqNum (Digit.divTerm n (literal 2) (.var (.there .here)))
        (Digit.divTerm n (literal 2) (.var .here)))))

variable (K W : M.Str)

def blocked := M.compStrVal (.var .here) flag.toOpen (ScopedEnv.cons w (ScopedEnv.cons W (Count.on M K)))

def blockedTerm (n : LFPNumTerm Γ) (k x : LFPStrTerm Γ) : LFPStrTerm Γ :=
  .compStr (.var .here) flag.toOpen (.consNum n (.consStr x (.consStr k .nil)))

theorem blocked_iff (v : M.Num) :
    M.bit (blocked M w K W) v ↔ M.lt v w ∧ ¬M.bit K v ∧
      ∃ i, M.lt i w ∧ M.bit W i ∧ varOf M w v = varOf M w i := by
  rw [blocked,M.compStr_bit,M.realize_toOpen]
  simp only [flag,Sigma0BFormula.Realize,Digit.div_spec,literal_spec]
  rfl

theorem double_bound : M.le (Count.total M (blocked M w K W) w)
    (M.mul (num M 2) (Count.total M W w)) := by
  apply Mask.coverCols M (table M w) W _ w w
  · intro i hi _
    apply two M w (varOf M w i)
    exact fun v hv hb => (table_iff M w hi hv).mp ((Mask.row_iff M _ _ _ w w hi hv).mp hb).2.2
  intro v hv hb
  obtain ⟨_,_,i,hi,hm,he⟩ := (blocked_iff M w K W v).mp hb
  exact ⟨i,hi,hm,(table_iff M w hi hv).mpr he⟩

section
variable (T D : M.Str) (N t : M.Num)
local notation "U" => used M T K D w N
local notation "X" => blocked M w K U
local notation "F" => flags M T N w t K

def fresh (i : M.Num) :=
  M.bit F i ∧ ∀ v, M.lt v w → M.bit X v → ¬M.bit T (coord M w i v)

def choose := M.minNumVal (.var (.there .here)) freeTest.toOpen (data M T X F w N)

theorem fresh_iff (i : M.Num) :
    freeTest.toOpen.Realize M.toLFPInterp (ScopedEnv.cons i (data M T X F w N)) ↔
      fresh M w K T D N t i := by
  rw [M.realize_toOpen]
  rfl

theorem next {B r P : M.Num} (ht : M.le t r) (hs : selected M T K D w N t)
    (hj : M.lt (Count.total M D N) P)
    (hmax : maximal M T K w N t B)
    (hv : M.lt (M.mul B (M.mul (num M 2) (M.mul r P))) (Link.count M T N w t K)) :
    fresh M w K T D N t (choose M w K T D N t) := by
  have hex : ∃ i, M.lt i N ∧ fresh M w K T D N t i := by
    by_contra! hn
    have hl : M.le (Link.count M T N w t K) (M.mul B (Count.total M X w)) := by
      apply Mask.coverRows M T F X w N
      · intro v hv hx
        apply M.le_trans _ (hmax v hv ((blocked_iff M w K U v).mp hx).2.1)
        apply Count.mono
        intro i hi he
        obtain ⟨hf,_,hb⟩ := (Mask.col_iff M _ _ _ w N hi hv).mp he
        obtain ⟨_,hw,hc⟩ := (matches_iff M T N w t K i).mp hf
        apply (matches_iff M T N w t _ i).mpr
        refine ⟨hi,hw,?_⟩
        intro j hj he'
        rcases ((extend_iff M K w v j).mp he').2 with hm|rfl
        · exact hc _ hj hm
        · exact hb
      intro i hi hf
      by_contra! ho
      exact hn i hi ⟨hf,ho⟩
    have hx := M.le_trans (used_le M T K D w N t hs)
      (M.le_trans (mulMonoR M ht _) (mulMonoL M r hj.1))
    have hy := M.le_trans (double_bound M w K U) (mulMonoL M _ hx)
    exact hv.2 (M.b7 _ _ hv.1 (M.le_trans hl (mulMonoL M B hy)))
  obtain ⟨i,hi,hf⟩ := hex
  have hm := Digit.found M (.var (.there .here)) freeTest.toOpen (data M T X F w N)
    (i := i) hi ((fresh_iff M w K T D N t i).mpr hf)
  exact (fresh_iff M w K T D N t _).mp hm.2

theorem disjoint {i : M.Num} (hf : fresh M w K T D N t i)
    (gap : M.lt (Count.total M K w) t) :
    M.lt i N ∧ fits M T w i t K ∧ ¬M.bit D i ∧
    ∀ j, M.lt j N → M.bit D j →
      ∀ a, M.lt a w → ¬M.bit K a → M.bit T (coord M w j a) →
      ∀ b, M.lt b w → ¬M.bit K b → M.bit T (coord M w i b) →
        varOf M w a ≠ varOf M w b := by
  obtain ⟨hi,ht⟩ := (matches_iff M T N w t K i).mp hf.1
  refine ⟨hi,ht,outside M T K D w N t hi ht gap ?_,?_⟩
  · rintro ⟨a,ha,hu,he⟩
    obtain ⟨_,_,_,_,hk,_⟩ := (used_iff M T K D w N a).mp hu
    exact hf.2 a ha ((blocked_iff ..).mpr ⟨ha,hk,a,ha,hu,rfl⟩) he
  intro j hj hd a ha hk hT b hb hk' hT' he
  have hu := (used_iff M T K D w N a).mpr ⟨ha,j,hj,hd,hk,hT⟩
  exact hf.2 b hb ((blocked_iff ..).mpr ⟨hb,hk',a,ha,hu,he.symm⟩) hT'

end

end Incidence

end FeasibleLowerBounds.Internal.Restriction
