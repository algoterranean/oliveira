module
public import FeasibleLowerBounds.Gates

/-! A polynomial-time scan of the encoded circuit. On valid inputs it realizes the full certified table. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace FP


open Encoding
variable {γ : Type} {e : γ ↪ Wd} {n s r P : ℕ}

abbrev Full := List Family × State
abbrev tableEnc := encProd (encList fEnc) redEnc

def pack {c : Net n s} (d : Table r P c) : Full := (List.ofFn d.v,d.bad,d.log)

def update (r : ℕ) (p : ℕ × ℕ) (s : Full) (g : Gate) : Full :=
  let F := lookup s.1 g.2.1
  let G := lookup s.1 g.2.2
  let red := compressAll r p.1 p.2 (raw r F G (op g.1))
  (red.1 :: s.1, s.2.1 ∪ lost r F G (op g.1), s.2.2 ++ red.2)

def increase (r : ℕ) (p : ℕ × ℕ) :=
  2*(2*fsize p.1 r (storage r (r*p.2))+1) +
    2*fsize p.1 (r+1) (loss r (r*p.2)) +
    storage r (r*p.2)^2 * (2*entrySize p.1 r p.2+1)

def table (r n P : ℕ) (gs : List Gate) :=
  gs.reverse.foldl (guardStep tableEnc (increase r) (update r) (n,P)) ([],∅,[])

theorem updateFP (r : ℕ) : ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × Full) × Gate => update r p.1.1 p.1.2 p.2)
    (encProd (encProd argsEnc tableEnc) gEnc) tableEnc := by
  have h := ComputableInPolyTime.fst (encProd argsEnc tableEnc) gEnc
  have hg := ComputableInPolyTime.snd (encProd argsEnc tableEnc) gEnc
  unfold gEnc at hg
  have hv := h.snd'.fst'
  have hf := lookupFP hv hg.snd'.fst'
  have ht := lookupFP hv hg.snd'.snd'
  have hred := compressFP r h.fst'.fst' h.fst'.snd' (rawFP r hg.fst' hf ht)
  have hb := unionFP families h.snd'.snd'.fst' (lostFP r hg.fst' hf ht)
  have hl := (ComputableInPolyTime.listAppend flowerEnc).comp
    (h.snd'.snd'.snd'.prod hred.snd')
  exact ((ComputableInPolyTime.cons fEnc).comp (hred.fst'.prod hv)).prod (hb.prod hl)

set_option maxHeartbeats 800000 in
theorem increaseFP (r : ℕ) : ComputableInPolyTime (increase r) argsEnc encUnary := by
  unfold argsEnc
  have ha := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const r).prod
    (ComputableInPolyTime.snd encUnary encUnary))
  have hs : ComputableInPolyTime (fun p : ℕ × ℕ => storage r (r*p.2))
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const (r+1)).prod
      ((ComputableInPolyTime.unary_pow r).comp ha))
  have hl : ComputableInPolyTime (fun p : ℕ × ℕ => loss r (r*p.2))
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const ((r+1)^2 * 2^r)).prod
      ((ComputableInPolyTime.unary_pow (r+1)).comp ha))
  have hsq : ComputableInPolyTime (fun p : ℕ × ℕ => storage r (r*p.2)^2)
      (encProd encUnary encUnary) encUnary := (ComputableInPolyTime.unary_pow 2).comp hs
  have he : ComputableInPolyTime (fun p : ℕ × ℕ => entrySize p.1 r p.2)
      (encProd encUnary encUnary) encUnary := by polytime [entrySize,fsize,vsize]
  have hh (i : ℕ) : ComputableInPolyTime (fun p : ℕ × ℕ => vsize p.1 i)
      (encProd encUnary encUnary) encUnary := by polytime [vsize]
  have h₁ := hh r
  have h₂ := hh (r+1)
  have add {f g : ℕ × ℕ → ℕ} (a : ComputableInPolyTime f argsEnc encUnary)
      (b : ComputableInPolyTime g argsEnc encUnary) :
      ComputableInPolyTime (fun p => f p + g p) argsEnc encUnary :=
    ComputableInPolyTime.unary_add.comp (a.prod b)
  have mul {f g : ℕ × ℕ → ℕ} (a : ComputableInPolyTime f argsEnc encUnary)
      (b : ComputableInPolyTime g argsEnc encUnary) :
      ComputableInPolyTime (fun p => f p * g p) argsEnc encUnary :=
    ComputableInPolyTime.unary_mul.comp (a.prod b)
  have frame {f : ℕ × ℕ → ℕ} (a : ComputableInPolyTime f argsEnc encUnary) :=
    add (mul (.const 2) a) (.const 1)
  exact add (add (mul (.const 2) (frame (mul hs (frame h₁))))
    (mul (.const 2) (mul hl (frame h₂)))) (mul hsq (frame he))

theorem tableFP (r : ℕ) {nn pp : γ → ℕ} {g : γ → List Gate}
    (hn : ComputableInPolyTime nn e encUnary) (hp : ComputableInPolyTime pp e encUnary)
    (hg : ComputableInPolyTime g e (encList gEnc)) :
    ComputableInPolyTime (fun x => table r (nn x) (pp x) (g x)) e tableEnc :=
  guardedFold (update r) (increase r) (hn.prod hp)
    ((ComputableInPolyTime.listReverse gEnc).comp hg) (.const ([],∅,[]))
    (updateFP r) (increaseFP r)

theorem update_eq {c : Net n s} (hr : 2 ≤ r) (hp : 2 ≤ P) (d : Table r P c)
    (o : Op) (x y : Wire n s) :
    update r (n,P) (pack d) (kind o,put x,put y) = pack (d.append hr hp o x y) := by
  have hop : op (kind o) = o := by cases o <;> rfl
  have hf := raw_bounded (d.wire hr hp x).bounded (d.wire hr hp y).bounded o
  simp only [update,pack,lookup_eq,hop,compress_eq hr hp hf,Table.append,List.ofFn_cons]

theorem unionLength (F G : Family) :
    (fEnc (F ∪ G)).length ≤ (fEnc F).length + (fEnc G).length := by
  simp only [fEnc,setLength]
  exact Nat.le.intro sum_union_inter

theorem lostLength {F G : Family} (hf : Bounded n r F) (hg : Bounded n r G)
    {A : ℕ} (hl : Links A F) (hl' : Links A G) (o : Op) :
    (fEnc (lost r F G o)).length ≤ fsize n (r+1) (loss r A) := by
  apply flength _ (lost_size hf hl hl' o)
  intro S hs
  cases o with
  | join => simp [lost] at hs
  | meet =>
    rw [lost_eq] at hs
    obtain ⟨hm,hc⟩ := mem_filter.mp hs
    obtain ⟨⟨U,V⟩,hh,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hv⟩ := mem_product.mp hh
    exact ⟨union_subset (hf _ hu).1 (hg _ hv).1,hc.le⟩


theorem append_size {c : Net n s} (hr : 2 ≤ r) (hp : 2 ≤ P) (d : Table r P c)
    (o : Op) (x y : Wire n s) :
    (tableEnc (pack (d.append hr hp o x y))).length ≤
    (tableEnc (pack d)).length + increase r (n,P) := by
  have hx := d.wire hr hp x
  have hy := d.wire hr hp y
  let red := reduce hr hp (raw_bounded hx.bounded hy.bounded o)
  have h₁ := family_size red.links red.bounded
    (Nat.mul_pos (show 0 < r by omega) (show 0 < P by omega))
  have hs := flength (fun S h => ⟨(red.bounded S h).1,(red.bounded S h).2.1⟩) h₁
  have hb := (unionLength d.bad _).trans (Nat.add_le_add_left
    (lostLength hx.bounded hy.bounded hx.links hy.links o) _)
  have hl := logLength hp red.legal ((Nat.le_add_right _ _).trans
    (red.length.trans (raw_rows d hr hp o x y)))
  have hl' : (logEnc (d.log ++ red.log)).length =
      (logEnc d.log).length + (logEnc red.log).length := by
    simp [logEnc,Turing.MultiTapeTM.length_encList]
  have he : pack (d.append hr hp o x y) =
      (red.family :: List.ofFn d.v,d.bad ∪ lost r (x.terms d.v) (y.terms d.v) o,
        d.log ++ red.log) := by simp only [pack,Table.append,List.ofFn_cons]; rfl
  rw [he]
  have hlf : (encList fEnc (red.family :: List.ofFn d.v)).length =
      2*(fEnc red.family).length+1+(encList fEnc (List.ofFn d.v)).length := by
    simp [Turing.MultiTapeTM.length_encList]
  simp only [tableEnc,redEnc,length_encProd,pack,hlf,hl',increase]
  omega

theorem table_eq (hr : 2 ≤ r) (hp : 2 ≤ P) (c : Net n s) :
    table r n P (gates c) = pack (build hr hp c) := by
  induction c with
  | empty => rfl
  | push c o x y ih =>
    have he : table r n P (gates (c.push o x y)) =
        guardStep tableEnc (increase r) (update r) (n,P) (table r n P (gates c))
          (kind o,put x,put y) := by simp [gates,table]
    rw [he,ih]
    simp only [guardStep,update_eq hr hp,build]
    exact ite_eq_left (append_size hr hp _ _ _ _)

end FP
end FeasibleLowerBounds
