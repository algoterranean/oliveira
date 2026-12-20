module
public import FeasibleLowerBounds.Compression

/-! Deterministic scans of occurring keys and of unused petals. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


def ordered (S : VSet) := S.sort (· ≤ ·)

theorem ordered_inj : Function.Injective ordered := by
  intro S T h
  simpa [ordered] using congrArg List.toFinset h

def precedes (S T : VSet) := ordered S ≤ ordered T
instance : DecidableRel precedes := fun S T => inferInstanceAs (Decidable (ordered S ≤ ordered T))
instance : IsTrans VSet precedes := ⟨fun _ _ _ h g => le_trans (show ordered _ ≤ _ from h) g⟩
instance : Std.Total precedes := ⟨fun S T => le_total (ordered S) (ordered T)⟩
instance : Std.Antisymm precedes := ⟨fun _ _ h g => ordered_inj (le_antisymm h g)⟩

def rows (F : Family) := F.sort precedes

@[simp] theorem mem_rows {F : Family} {S : VSet} : S ∈ rows F ↔ S ∈ F :=
  mem_sort _

def firstRow (F : Family) := (rows F).head?.getD ∅

theorem first_mem {F : Family} (h : F.Nonempty) : firstRow F ∈ F := by
  obtain ⟨S,hs⟩ := h
  apply mem_rows.mp
  have := mem_rows.mpr hs
  unfold firstRow
  cases he : rows F with
  | nil => simp [he] at this
  | cons s l => simp

def keys (F : Family) :=
  (rows F).flatMap fun S => (rows S.powerset).map (fun U => (S.card,U))

def violations (A : ℕ) (F : Family) :=
  (keys F).filter fun p => decide (A^(p.1-p.2.card) < (link F p.1 p.2).card)

def worst (A : ℕ) (F : Family) := (violations A F).argmax (fun p => p.2.card)

variable {n r A P t : ℕ} {U : VSet} {F : Family}

theorem violations_iff : (t,U) ∈ violations A F ↔
    A^(t-U.card) < (link F t U).card := by
  rw [violations,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨S,hs,ht,hu⟩ := violation_nonempty h
  exact List.mem_flatMap.mpr ⟨S,mem_rows.mpr hs,List.mem_map.mpr
    ⟨U,mem_rows.mpr (mem_powerset.mpr hu),by rw [ht]⟩⟩

theorem clean (h : worst A F = none) : Links A F := by
  intro t U
  by_contra! hh
  have := violations_iff.mpr hh
  rw [List.argmax_eq_none.mp h] at this
  contradiction

theorem worst_spec (h : worst A F = some (t,U)) :
    A^(t-U.card) < (link F t U).card ∧
    ∀ v ∉ U, (link F t (insert v U)).card ≤ A^(t-U.card-1) := by
  obtain ⟨h₁,h₂,_⟩ := List.argmax_eq_some_iff.mp h
  refine ⟨violations_iff.mp h₁,fun v hv => ?_⟩
  by_contra! hh
  have hmem : (t,insert v U) ∈ violations A F := by
    rw [violations_iff,card_insert_of_notMem hv,← Nat.sub_sub]
    exact hh
  have hm : (insert v U).card ≤ U.card := h₂ _ hmem
  rw [card_insert_of_notMem hv] at hm
  omega

def options (D : Family) (U : VSet) (L : Family) :=
  L.filter fun S => S ∉ D ∧ ∀ T ∈ D, Disjoint (S \ U) (T \ U)

def greedy (L : Family) (U : VSet) : ℕ → Family
  | 0 => ∅
  | j+1 =>
    let D := greedy L U j
    insert (firstRow (options D U L)) D

theorem greedy_spec (hr : 0 < r) (ht : t ≤ r)
    (hw : worst (r*P) F = some (t,U)) (j : ℕ) (hj : j ≤ P) :
    let D := greedy (link F t U) U j
    D ⊆ link F t U ∧ D.card = j ∧ (D : Set VSet).PairwiseDisjoint (fun S => S \ U) := by
  induction j with
  | zero => exact ⟨empty_subset _,rfl,by simp [greedy]⟩
  | succ j ih =>
    obtain ⟨hd,hc,hdis⟩ := ih (by omega)
    obtain ⟨hv,hmax⟩ := worst_spec hw
    have hne : (options (greedy (link F t U) U j) U (link F t U)).Nonempty := by
      obtain ⟨S,hs,hn,hh⟩ := greedy_next hr ht hv hmax hd (by omega)
      exact ⟨S,mem_filter.mpr ⟨hs,hn,hh⟩⟩
    obtain ⟨hs,hn,hh⟩ := mem_filter.mp (first_mem hne)
    simp only [greedy]
    refine ⟨insert_subset hs hd,by erw [card_insert_of_notMem hn,hc],?_⟩
    rw [coe_insert]
    intro X hx Y hy hne
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact (hne rfl).elim
    · exact hh _ hy
    · exact (hh _ hx).symm
    · exact hdis hx hy hne

def bundle (F : Family) (P t : ℕ) (U : VSet) : Flower :=
  ⟨U,greedy (link F t U) U P,t-U.card⟩

theorem bundle_spec (hr : 0 < r) (hf : Bounded n r F)
    (hw : worst (r*P) F = some (t,U)) :
    Legal n r P (bundle F P t U) ∧ (bundle F P t U).rows ⊆ F := by
  have hv := (worst_spec hw).1
  obtain ⟨S,hs,he,_⟩ := violation_nonempty hv
  have ht := he.symm.le.trans (hf S hs).2.1
  obtain ⟨hd,hc,hdis⟩ := greedy_spec hr ht hw P le_rfl
  have hlt := gap hv
  refine ⟨⟨?_,Nat.sub_pos_of_lt hlt,hc,?_,hdis⟩,fun _ hT => (mem_link.mp (hd hT)).1⟩
  · change U.card + (t-U.card) ≤ r
    omega
  · intro T hT
    obtain ⟨hm,he',hu⟩ := mem_link.mp (hd hT)
    exact ⟨hu,(hf T hm).1,(card_sdiff_of_subset hu).trans (by rw [he']; rfl)⟩



def StepType (n r P fuel : ℕ) :=
  (F : Family) → Bounded n r F → F.card ≤ fuel → Reduction n r P F

def advance (hr : 2 ≤ r) (hp : 2 ≤ P) {fuel : ℕ} (prev : StepType n r P fuel)
    (F : Family) (hf : Bounded n r F) (hle : F.card ≤ fuel+1) : Reduction n r P F :=
    match hw : worst (r*P) F with
    | none => ⟨F,[],hf,clean hw,by simp,by simp,fun _ h => h,fun _ _ h => h⟩
    | some (t,U) =>
      let f := bundle F P t U
      have hm : Legal n r P f ∧ f.rows ⊆ F := bundle_spec (by omega) hf hw
      have hs := replace_smaller hp hm.1 hm.2
      let d := prev (replace F f) (replace_bounded hp hm.1 hf) (by omega)
      ⟨d.family,f :: d.log,d.bounded,d.links,
       by have := d.length; rw [List.length_cons]; omega,
       by rw [List.forall_mem_cons]; exact ⟨hm.1,d.legal⟩,
       fun K p => d.pos K (replace_pos hm.1 p),
       fun a ha p => replace_neg hm.2 (ha f (.head _))
        (d.neg a (fun g hg => ha _ (.tail _ hg)) p)⟩

/-- A call that exhausts the counter has an empty family. -/
def scan (hr : 2 ≤ r) (hp : 2 ≤ P) : (fuel : ℕ) → StepType n r P fuel
  | 0 => fun F hf hle =>
    ⟨F,[],hf,by
      intro t U
      exact (card_filter_le _ _).trans (hle.trans (Nat.zero_le _)),
      by simp,by simp,fun _ h => h,fun _ _ h => h⟩
  | k+1 => advance hr hp (scan hr hp k)

def reduce (hr : 2 ≤ r) (hp : 2 ≤ P) (hf : Bounded n r F) : Reduction n r P F :=
  scan hr hp F.card F hf (le_refl _)

end FeasibleLowerBounds
