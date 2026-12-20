module
public import FeasibleLowerBounds.Batch

/-! The positive test for a nonstandard sequence of bounded gate families. Every participating pair survives truncation on the chosen transversal. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Count
variable (M : VPVModel.{u})

theorem tail_empty (X : M.Str) {n m : M.Num} (hle : M.le n m)
    (h : ∀ i, M.lt i m → M.bit X i → M.lt i n) : total M X m = total M X n := by
  let y := LFPNumTerm.var (Γ := [.num,.num,.str]) .here
  let x := LFPNumTerm.var (Γ := [.num,.num,.str]) (.there .here)
  let s := LFPStrTerm.svar (Γ := [.num,.num,.str]) (.there (.there .here))
  let φ := OpenFormula.imp (.leNum x y) (.eqNum (term s y) (term s x))
  refine upto M φ (ScopedEnv.cons n (on M X)) m ?_ ?_ hle
  · intro hn
    change total M X M.zero = total M X n
    rw [M.b7 n M.zero hn (M.b9 _)]
  intro i hi ih hn
  change total M X (M.add i M.one) = total M X n
  by_cases he : n = M.add i M.one
  · rw [he]
  have hn' := (M.b11 _ _).mpr ⟨hn,he⟩
  rw [miss M (show ¬ M.bit X i from fun hb => (ltLe M (h i hi hb) hn').2 rfl)]
  exact ih hn'

end Count

namespace Batch
open Link Descent Family Layers Small
variable (M : VPVModel.{u}) (S T : M.Str) (H C w r P : M.Num) (q : ℕ)

def valid := ∀ g, M.lt g H →
  regular M (table M S C w g) w (height M S C w g) r ∧
  links M (table M S C w g) w (height M S C w g) r P q

def charge := M.mul (num M ((q+1)*2^q)) (pow M (M.mul r P) (q+1))

def marks (g : M.Num) :=
  Rectangle.line M false (flags M S T H C w q) (block M C) (block M C) g

theorem exact_count {g : M.Num} (hg : M.lt g H) :
    Count.total M (marks M S T H C w q g) (block M C) =
      Count.total M (Pairs.flags M (table M S C w g) (table M T C w g)
        (height M S C w g) (height M T C w g) w q) (bound M S T C w g) := by
  have hl := bound_le M S T C w g
  have hm (e : M.Num) (he : M.lt e (block M C)) :
      M.bit (marks M S T H C w q g) e ↔ M.lt e (bound M S T C w g) ∧
        Count.total M (joint M S T C w g e) w = num M (q+1) :=
    (Rectangle.rowBit _ _ _ _ _).trans ((and_iff_right he).trans (mark M S T H C w q hg he))
  rw [Count.tail_empty M _ hl (fun i hi h => ((hm i hi).mp h).1)]
  apply Count.congr M
  intro e he
  rw [hm e (ltLe M he hl),and_iff_right he]
  obtain ⟨hi,hj,heq⟩ := Digit.split M (height M S C w g) (height M T C w g) e he
  exact ((Pairs.flag M _ _ _ _ w q hi hj).symm.trans (by rw [heq]))

variable (hr : r = num M q) (hs : valid M S H C w r P q) (ht : valid M T H C w r P q)

include hr hs ht in
theorem count :
    M.le (Count.total M (flags M S T H C w q) (slots M H C))
      (M.mul H (charge M r P q)) := by
  rw [slots,Rectangle.flat,mulComm M H]
  apply Rectangle.rowBound
  intro g hg
  change M.le (Count.total M (marks M S T H C w q g) (block M C)) _
  rw [exact_count M S T H C w q hg]
  obtain ⟨rs,ls⟩ := hs g hg
  obtain ⟨rt,lt⟩ := ht g hg
  exact Pairs.sharp M _ _ _ _ w r P q hr rs rt ls lt


def answer (q : ℕ) (b : LFPNumTerm Args) :=
  Avoid.term (q+1) b n Z logTerm (flagTerm q)

def selected (b : M.Num) :=
  Avoid.choose M (q+1) b w (slots M H C) (log M S T H C w) (flags M S T H C w q)

theorem answer_spec (b : LFPNumTerm Args) :
    (answer q b).eval M.toLFPInterp (data M S T H C w) =
      selected M S T H C w q (b.eval M.toLFPInterp (data M S T H C w)) := by
  rw [answer,Avoid.term_spec,log_spec,flags_spec]
  rfl

def survives (K : M.Str) :=
  ∀ g, M.lt g H → ∀ i, M.lt i (height M S C w g) → ∀ j, M.lt j (height M T C w g) →
    let U := Count.union M w (row M (table M S C w g) w i) (row M (table M T C w g) w j)
    Simulation.included M w K U → M.le (Count.total M U w) r

theorem safe (K : M.Str) (hb : M.le (M.len K) w) (hk : Count.total M K w = num M (q+1))
    (ha : Avoid.avoids M w (slots M H C) (log M S T H C w) (flags M S T H C w q) K) :
    survives M S T H C w (num M q) K := by
  intro g hg i hi j hj U h
  by_contra hn
  have hle := Count.mono M h
  have he : Count.total M U w = Count.total M K w :=
    M.b7 _ _ hle (by rw [hk]; exact (succ_le M).mpr (notLe M hn))
  have eq : U = K :=
    Compact.row_ext M w (leFromBits M fun _ hx => ((Count.or_iff _ _ _ _ _).mp hx).1) hb
      (Count.same M h he)
  let a := height M S C w g
  let b := height M T C w g
  let e := coord M b i j
  have hlt : M.lt e (bound M S T C w g) := by
    have hh := coord_lt M M.zero hi hj
    unfold coord at hh
    rw [M.b3] at hh
    exact hh
  have hl := ltLe M hlt (bound_le M S T C w g)
  have hu : joint M S T C w g e = K := by
    obtain ⟨hd,hr'⟩ := Digit.decode M a b hi hj
    unfold a b at hd hr'
    unfold e b
    simp only [joint,hd,hr']
    exact eq
  have hm := (mark M S T H C w q hg hl).mpr ⟨hlt,by rw [hu,hk]⟩
  exact ha _ (inside M H C hg hl) hm ((log_row M S T H C w hg hl).trans hu)

include hr hs ht in
theorem positive (b : M.Num) (hw : M.le (Catalogue.span M b (q+1)) w)
    (hsmall : M.lt (M.mul H (charge M r P q)) (pow M b (q+1))) :
    let K := selected M S T H C w q b
    M.le (M.len K) w ∧ Count.total M K w = num M (q+1) ∧ survives M S T H C w r K := by
  have hv := leLt M (count M S T H C w r P q hr hs ht) hsmall
  obtain ⟨hb,hk,ha⟩ := Avoid.correct M _ b w _ (log M S T H C w) _ hw hv
  exact ⟨hb,hk,hr.symm ▸ safe M S T H C w q _ hb hk ha⟩

end Batch

end Internal
end FeasibleLowerBounds
