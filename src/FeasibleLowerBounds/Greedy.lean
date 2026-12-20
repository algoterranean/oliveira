module
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
public import FeasibleLowerBounds.Keys

/-! Feasibility of the disjoint-petal scan, including an accumulator size bound. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


variable {α γ : Type} {enc : γ ↪ Wd}

theorem setLength [DecidableEq α] (d : Sorter α) (S : Finset α) :
    (d.set S).length = ∑ x ∈ S, (2*(d.enc x).length+1) := by
  change (encList d.enc (S.sort d.rel)).length = _
  rw [Turing.MultiTapeTM.length_encList,← List.sum_toFinset _ (sort_nodup _ _),sort_toFinset]

theorem setMono [DecidableEq α] (d : Sorter α) {S T : Finset α} (h : S ⊆ T) :
    (d.set S).length ≤ (d.set T).length := by
  rw [setLength,setLength]
  exact sum_le_sum_of_subset h

theorem insertLength [DecidableEq α] (d : Sorter α) (a : α) (S : Finset α) :
    (d.set (insert a S)).length ≤ (d.set S).length + (2*(d.enc a).length+1) := by
  by_cases h : a ∈ S
  · rw [insert_eq_of_mem h]; omega
  rw [setLength,setLength,sum_insert h,add_comm]

theorem elemLength [DecidableEq α] (d : Sorter α) {x : α} {S : Finset α} (hx : x ∈ S) :
    2*(d.enc x).length+1 ≤ (d.set S).length := by
  have h := setMono d (singleton_subset_iff.mpr hx)
  simpa only [setLength,sum_singleton] using h

theorem firstFP : ComputableInPolyTime firstRow fEnc vEnc := by
  have h := (listOf families).listGetDWithInput (.const 0) ∅
  apply h.of_enc_eq
  intro p
  rw [firstRow,List.head?_eq_getElem?,List.getD_eq_getElem?_getD]
  rfl

variable {d l : γ → Family} {u : γ → VSet}

theorem optionsFP (hd : ComputableInPolyTime d enc fEnc)
    (hu : ComputableInPolyTime u enc vEnc) (hl : ComputableInPolyTime l enc fEnc) :
    ComputableInPolyTime (fun x => options (d x) (u x) (l x)) enc fEnc := by
  apply filterFP families hl
    (fun x S => S ∉ d x ∧ ∀ T ∈ d x, Disjoint (S \ u x) (T \ u x))
  have hp := ComputableInPolyTime.fst enc vEnc
  have hs := ComputableInPolyTime.snd enc vEnc
  have hn := memFP families hs (hd.comp hp)
  have hb := hu.comp hp
  have h := ((listOf families).comp (hd.comp hp)).allWithInput (test := fun p T =>
    decide (Disjoint (p.2 \ u p.1) (T \ u p.1)))
    (disjointFP vertices ((sdiffFP vertices hs hb).comp (.fst _ _))
      (sdiffFP vertices (.snd _ _) (hb.comp (.fst _ _))))
  have ha : ComputableInPolyTime (fun p : γ × VSet => decide
      (∀ T ∈ d p.1, Disjoint (p.2 \ u p.1) (T \ u p.1)))
      (encProd enc vEnc) encBool := by
    apply h.of_enc_eq
    intro p
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [Sorter.lst]
  simp only [Bool.decide_and,decide_not]
  polytime

theorem greedyLength (L U D) :
    (fEnc (insert (firstRow (options D U L)) D)).length ≤
      (fEnc D).length + ((fEnc L).length + 1) := by
  apply (insertLength families _ D).trans
  apply Nat.add_le_add_left
  by_cases he : (options D U L).Nonempty
  · exact le_trans (elemLength families (mem_filter.mp (first_mem he)).1)
      (Nat.le_succ _)
  · rw [not_nonempty_iff_eq_empty.mp he]
    have : firstRow ∅ = ∅ := by simp [firstRow,rows]
    rw [this]
    change 2*(vertices.set ∅).length+1 ≤ _
    simp [setLength]

theorem greedyFP {j : γ → ℕ} (hl : ComputableInPolyTime l enc fEnc)
    (hu : ComputableInPolyTime u enc vEnc) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun p => greedy (l p) (u p) (j p)) enc fEnc := by
  let step := fun (p : Family × VSet) (D : Family) (_ : ℕ) =>
    insert (firstRow (options D p.2 p.1)) D
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth (step := step)
    (hl.prod hu) hj.unary_range' (.const ∅) (encB := fEnc)
    (by
      have hp := ComputableInPolyTime.fst (encProd (encProd fEnc vEnc) fEnc) encUnary
      exact insertFP families (firstFP.comp (optionsFP hp.snd' hp.fst'.snd'
        hp.fst'.fst')) hp.snd')
    (hl.polyBounded_length.add (.const 1))
    (fun _ D _ _ => greedyLength _ _ D)
  apply h.of_enc_eq
  intro p
  congr 1
  generalize j p = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,← ih]
    rfl

end FP
end FeasibleLowerBounds
