module
public import FeasibleLowerBounds.Syntax
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

/-! A polynomial-time evaluator for the actual binary circuit on a row-major bit matrix. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace Encoding


variable {n s : ℕ}

theorem gates_written {l : List Gate} {c : Prefix n} (h : parseGates n l = some c) :
    gates c.2 = l := by
  induction l generalizing c with
  | nil =>
    have he : (⟨0,.empty⟩ : Prefix n) = c := Option.some.inj h
    rw [← he]
    rfl
  | cons g l ih =>
    simp only [parseGates,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨d,hd,x,hx,y,hy,rfl⟩ := h
    have ho : kind (op g.1) = g.1 := by cases g.1 <;> rfl
    simp only [gates,ih hd,put_get hx,put_get hy,ho]

theorem write_read {w : Word} {c : Parsed n} (h : read n w = some c) : write c.2 = w := by
  unfold read at h
  split at h
  · contradiction
  · rename_i he
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨d,hd,v,hv,rfl⟩ := h
    simp only [write,gates_written hd,put_get hv,Prod.mk.eta]
    simpa [canonical] using he

def bit (n : ℕ) (g : Word) (i j : ℕ) := g.getD (i*n+j) false

def wireBit (n : ℕ) (g buf : Word) (a : Address) :=
  if a.1 < 2 then decide (a.1 = 1)
  else if a.1 = 2 then buf.getD a.2 false
  else bit n g (a.1-3) a.2

def tick (p : ℕ × Word) (buf : Word) (g : Gate) :=
  let l := wireBit p.1 p.2 buf g.2.1
  let r := wireBit p.1 p.2 buf g.2.2
  (if g.1 then l && r else l || r) :: buf

def vals (n : ℕ) (g : Word) (l : List Gate) :=
  l.reverse.foldl (tick (n,g)) []

def val (n : ℕ) (w g : Word) :=
  let q := cDecoder.decode w
  wireBit n g (vals n g q.1) q.2

def Matches (n : ℕ) (g : Word) (G : Graph) :=
  ∀ i < n, ∀ j < n, bit n g i j = true ↔ G i j

theorem flatten_row {xs : List Word} (h : ∀ x ∈ xs, x.length = n)
    {i j : ℕ} (hi : i < xs.length) (hj : j < n) :
    xs.flatten[i*n+j]? = (xs[i]?.getD [])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.flatten_cons,List.getElem?_cons_zero,
        Option.getD_some,List.getElem?_append_left (show j < x.length by omega)]
    | succ i =>
      simp only [List.flatten_cons,List.getElem?_cons_succ,Nat.succ_mul]
      rw [List.getElem?_append_right (by omega),h.1,show i*n+n+j-n = i*n+j by omega]
      exact ih h.2 (by simpa using hi)

theorem matrix_matches (n : ℕ) (y : Answer) :
    Matches n (matrix n y).flatten y.graph := by
  intro i hi j hj
  obtain ⟨hlen,hw⟩ := matrix_size n y
  rw [bit,List.getD_eq_getElem?_getD,flatten_row hw (by omega) hj]
  exact matrix_spec y hi hj

theorem wire_iff {g buf : Word} {G : Graph} {v : Fin s → Prop} (h : Matches n g G)
    (hv : ∀ i : Fin s, buf.getD i.val false = true ↔ v i) (x : Wire n s) :
    wireBit n g buf (put x) = true ↔ x.value G v := by
  cases x with
  | zero | one => simp [put,wireBit,Wire.value]
  | gate i => exact hv i
  | edge i j _ =>
    simp only [put,wireBit,Wire.value]
    simp [show ¬i.val+3 < 2 by omega,show i.val+3 ≠ 2 by omega]
    exact h _ i.isLt _ j.isLt

theorem tick_iff (o : Op) (a b : Bool) :
    (if kind o then a && b else a || b) = true ↔ o.eval (a = true) (b = true) := by
  cases o <;> simp [kind,Op.eval]

theorem vals_iff {g : Word} {G : Graph} (h : Matches n g G) (c : Net n s) :
    ∀ i : Fin s, (vals n g (gates c)).getD i.val false = true ↔ c.values G i := by
  induction c with
  | empty => intro i; exact i.elim0
  | push c o x y ih =>
    intro i
    have he : vals n g (gates (c.push o x y)) =
        tick (n,g) (vals n g (gates c)) (kind o,put x,put y) := by
      simp [vals,gates]
    rw [he]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,tick,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,
        Option.getD_some,Net.values,Fin.cons_zero,tick_iff,wire_iff h ih]
    | succ i =>
      simp only [Fin.val_succ,tick,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
        Net.values,Fin.cons_succ]
      simpa only [List.getD_eq_getElem?_getD] using ih i

theorem val_iff {g w : Word} {G : Graph} {C : Circuit n s}
    (h : Matches n g G) (hw : read n w = some ⟨s,C⟩) : val n w g = true ↔ C.value G := by
  have hh : write C = w := write_read hw
  rw [← hh,val,write,Decoder.decode_enc]
  exact wire_iff h (vals_iff h C.net) C.out


theorem wireBitFP {α : Type} {enc : α ↪ Word} {n : α → ℕ} {g buf : α → Word}
    {a : α → Address} (hn : ComputableInPolyTime n enc encUnary)
    (hg : ComputableInPolyTime g enc encBits)
    (hv : ComputableInPolyTime buf enc encBits)
    (ha : ComputableInPolyTime a enc aEnc) :
    ComputableInPolyTime (fun p => wireBit (n p) (g p) (buf p) (a p)) enc encBool := by
  unfold aEnc at ha
  have hi := ha.fst'
  have hj := ha.snd'
  have hs := hv.bitsGetDWithInput hj false
  have hp : ComputableInPolyTime (fun p => ((a p).1-3)*n p+(a p).2) enc encUnary := by polytime
  have he := hg.bitsGetDWithInput hp false
  polytime [wireBit,bit]

theorem tickFP : ComputableInPolyTime
    (fun x : ((ℕ × Word) × Word) × Gate => tick x.1.1 x.1.2 x.2)
    (encProd (encProd (encProd encUnary encBits) encBits) gEnc) encBits := by
  have h := ComputableInPolyTime.fst (encProd (encProd encUnary encBits) encBits) gEnc
  have ht := ComputableInPolyTime.snd (encProd (encProd encUnary encBits) encBits) gEnc
  unfold gEnc at ht
  have hc := ht.fst'
  have hx := wireBitFP h.fst'.fst' h.fst'.snd' h.snd' ht.snd'.fst'
  have hy := wireBitFP h.fst'.fst' h.fst'.snd' h.snd' ht.snd'.snd'
  have head : ComputableInPolyTime
      (fun x : ((ℕ × Word) × Word) × Gate =>
        if x.2.1 then wireBit x.1.1.1 x.1.1.2 x.1.2 x.2.2.1 &&
          wireBit x.1.1.1 x.1.1.2 x.1.2 x.2.2.2
        else wireBit x.1.1.1 x.1.1.2 x.1.2 x.2.2.1 ||
          wireBit x.1.1.1 x.1.1.2 x.1.2 x.2.2.2)
      (encProd (encProd (encProd encUnary encBits) encBits) gEnc) encBool := by
    polytime
  exact (head.of_enc_eq (encD := encBits) (g := fun x =>
    [(tick x.1.1 x.1.2 x.2).headD false]) (fun _ => rfl)).bitsAppend h.snd'

theorem valFP : ComputableInPolyTime
    (fun p : (ℕ × Word) × Word => val p.1.1 p.2 p.1.2)
    (encProd (encProd encUnary encBits) encBits) encBool := by
  have h := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
  have hc := cDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd
    (encProd encUnary encBits) encBits)
  unfold cEnc at hc
  have hl := (ComputableInPolyTime.listReverse gEnc).comp hc.fst'
  have hv := ComputableInPolyTime.foldlWith_of_bounded_growth (step := tick) h hl
    (.const []) tickFP (PolyBounded.const 1) (by intros; rfl)
  exact wireBitFP h.fst' h.snd' hv hc.snd'

end Encoding
end FeasibleLowerBounds
