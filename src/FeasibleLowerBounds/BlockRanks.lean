module
public import FeasibleLowerBounds.MaskedAverage

/-! Blocks of internal active ranks. The last rank included is b²−1, even when the active count is larger. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Sparse
open Count
local notation "E" => M.toLFPInterp

theorem lt_not_le {a b : M.Num} (h : M.lt a b) : ¬M.le b a :=
  fun he => h.2 (M.b7 _ _ h.1 he)

theorem partition (n : M.Num) (Z X Y : M.Str)
    (hp : ∀ v, M.lt v n → (M.bit Z v ↔ M.bit X v ∨ M.bit Y v))
    (hd : ∀ v, M.lt v n → M.bit X v → ¬M.bit Y v) :
    total M Z n = M.add (total M X n) (total M Y n) := by
  rw [← incl_excl]
  have h : total M (inter M n X Y) n = M.zero := by
    apply no_hits
    intro i hi hx
    obtain ⟨_,ha,hb⟩ := (and_iff ..).mp hx
    exact hd _ hi ha hb
  rw [h,M.b3]
  exact Count.congr M (fun i hi => (hp i hi).trans
    ((or_iff M n X Y i).trans (and_iff_right hi)).symm)

def beforeTest : OpenFormula [.num,.num,.num,.str] :=
  let A := LFPStrTerm.svar (.there (.there (.there .here)))
  .and (.bit A (.var .here)) (.leNum (.add (Count.term A (.var .here)) .one)
    (.var (.there (.there .here))))

def beforeTerm (n : LFPNumTerm Γ) (A : LFPStrTerm Γ) (k : LFPNumTerm Γ) :=
  LFPStrTerm.compStr (.var .here) beforeTest (.consNum n (.consNum k (.consStr A .nil)))

variable (n : M.Num) (A : M.Str)

def before (k : M.Num) :=
  M.compStrVal (.var .here) beforeTest (ScopedEnv.cons n (ScopedEnv.cons k (on M A)))

theorem before_iff (k v : M.Num) :
    M.bit (before M n A k) v ↔ M.lt v n ∧ M.bit A v ∧ M.lt (total M A v) k := by
  rw [before,M.compStr_bit]
  exact and_congr Iff.rfl (and_congr Iff.rfl (succ_le M))

theorem before_size {k : M.Num} (h : M.le k (total M A n)) :
    total M (before M n A k) n = k := by
  obtain ⟨i,hi,he⟩ : ∃ i, M.le i n ∧ total M A i = k := by
    by_cases he : k = total M A n
    · exact ⟨n,reflN _ _,he.symm⟩
    obtain ⟨i,hi,_,he⟩ := index_surj M (show M.lt k (total M A n) from ⟨h,he⟩)
    exact ⟨i,hi.1,he⟩
  rw [tail_empty M _ hi (by
    intro j _ hj
    have hx := ((before_iff ..).mp hj).2.2
    by_contra hn
    exact hn (notLe M fun h => lt_not_le M hx (he ▸ prefix_le M A h)))]
  apply Eq.trans _ he
  exact Count.congr M fun j hj => ⟨fun hb => ((before_iff ..).mp hb).2.1,
    fun hb => (before_iff ..).mpr ⟨ltLe M hj hi,hb,he ▸ index_lt M hj hb⟩⟩

variable (b i : M.Num)

def current := Flip.minus M n (before M n A (M.mul (M.add i M.one) b))
  (before M n A (M.mul i b))

def future := Flip.minus M n A (before M n A (M.mul i b))

theorem current_iff (v : M.Num) :
    M.bit (current M n A b i) v ↔ M.lt v n ∧
      M.bit (before M n A (M.mul (M.add i M.one) b)) v ∧
      ¬M.bit (before M n A (M.mul i b)) v := Flip.minus_iff ..

theorem earlier {i j : M.Num} (h : M.le i j) {v : M.Num}
    (hx : M.bit (before M n A (M.mul i b)) v) :
    M.bit (before M n A (M.mul j b)) v := by
  obtain ⟨hv,ha,he⟩ := (before_iff ..).mp hx
  exact (before_iff ..).mpr ⟨hv,ha,ltLe M he (mulMonoR M h _)⟩

theorem current_size (h : M.le (M.mul b b) (total M A n)) (hi : M.lt i b) :
    total M (current M n A b i) n = b := by
  have hs := M.le_trans (mulMonoR M ((succ_le M).mpr hi) b) h
  have hl := M.le_trans (mulMonoR M hi.1 b) h
  have e := partition M n (before M n A (M.mul (M.add i M.one) b))
    (before M n A (M.mul i b)) (current M n A b i) (by
      intro v hv
      rw [current_iff]
      have he := @earlier M n A b i (M.add i M.one) (succN M i).1 v
      tauto) (fun _ _ hm hx => ((current_iff ..).mp hx).2.2 hm)
  rw [before_size M n A hs,before_size M n A hl,succMul] at e
  exact addCancelL M e.symm

def overlap (n : M.Num) (X Y : M.Str) := total M (inter M n X Y) n

theorem overlap_le (X Y : M.Str) : M.le (overlap M n X Y) (total M X n) :=
  Count.mono M (fun _ _ hx => ((and_iff ..).mp hx).2.1)

theorem future_split (S : M.Str) :
    overlap M n S (future M n A b i) =
      M.add (overlap M n S (future M n A b (M.add i M.one))) (overlap M n S (current M n A b i)) := by
  apply partition
  · intro v hv
    have hm := @earlier M n A b i (M.add i M.one) (succN M i).1 v
    have ha : M.bit (before M n A (M.mul (M.add i M.one) b)) v → M.bit A v :=
      fun h => ((before_iff ..).mp h).2.1
    simp only [and_iff,current_iff,future,Flip.minus_iff]
    tauto
  intro v _ hx hy
  exact ((Flip.minus_iff ..).mp ((and_iff ..).mp hx).2.2).2.2
    ((current_iff ..).mp ((and_iff ..).mp hy).2.2).2.1

theorem overlap_extend {v : M.Num} {X Y : M.Str} (hv : M.lt v n) (hn : ¬ M.bit Y v)
    (hx : M.bit X v) :
    overlap M n X (Petal.extend M Y n v) = M.add (overlap M n X Y) M.one := by
  unfold overlap
  rw [← Count.extend M hv (show ¬ M.bit (inter M n X Y) v by simp [and_iff,hn])]
  apply Count.congr
  intro j hj
  by_cases h : j = v
  · subst j; simp [and_iff,Petal.extend_iff,hx,hv]
  simp [and_iff,Petal.extend_iff,h,hj]

theorem overlap_skip {v : M.Num} {X : M.Str} (Y : M.Str) (hx : ¬ M.bit X v) :
    overlap M n X (Petal.extend M Y n v) = overlap M n X Y := by
  apply Count.congr
  intro j hj
  by_cases h : j = v
  · subst j; simp [and_iff,hx]
  simp [and_iff,Petal.extend_iff,h,hj]


end Sparse


end FeasibleLowerBounds.Internal.Restriction
