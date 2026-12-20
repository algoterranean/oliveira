module
public import FeasibleLowerBounds.Encoding

/-! A polynomial-time checker for the well-formed circuit predicate and the number of gates. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Turing.MultiTapeTM Cslib.Encoding
namespace Encoding


def addressOK (n s : ℕ) (a : Address) :=
  if a.1 < 2 then decide (a.2 = 0)
  else if a.1 = 2 then decide (a.2 < s)
  else decide (a.1-3 < n) && decide (a.2 < n) && !decide (a.1-3 = a.2)

theorem address_spec (n s : ℕ) (a : Address) :
    addressOK n s a = (get n s a).isSome := by
  rcases a with ⟨i,j⟩
  match i with
  | 0 => cases j <;> simp [addressOK,get]
  | 1 => cases j <;> simp [addressOK,get]
  | 2 => simp [addressOK,get]; split <;> simp_all
  | i+3 =>
    have h : ¬i+3 < 2 := by omega
    have h' : i+3 ≠ 2 := by omega
    simp [addressOK,get,h,h']
    split <;> simp_all

def gatesOK (n : ℕ) (l : List Gate) :=
  l.reverse.zipIdx.all (fun p => addressOK n p.2 p.1.2.1 && addressOK n p.2 p.1.2.2)

theorem parse_length {n : ℕ} {l : List Gate} {c : Prefix n} (h : parseGates n l = some c) :
    c.1 = l.length := by
  induction l generalizing c with
  | nil =>
    simp [parseGates] at h
    exact (congrArg Sigma.fst h.symm)
  | cons g l ih =>
    simp only [parseGates, bind, Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨d,hd,_,_,_,_,rfl⟩ := h
    simp [ih hd]

theorem gates_spec (n : ℕ) (l : List Gate) :
    gatesOK n l = (parseGates n l).isSome := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have h : gatesOK n (g :: l) =
        (gatesOK n l && (addressOK n l.length g.2.1 && addressOK n l.length g.2.2)) := by
      simp [gatesOK,List.zipIdx_append]
    rw [h,ih,address_spec,address_spec]
    cases he : parseGates n l with
    | none => simp [parseGates,he]
    | some d =>
      have hd := parse_length he
      rcases d with ⟨s,d⟩
      change s = _ at hd
      subst s
      simp [parseGates,he,Option.isSome_bind]
      cases get n l.length g.2.1 <;> simp

def mon (p : Word × Word) :=
  let c := cDecoder.decode p.2
  canonical p.2 && gatesOK p.1.length c.1 && addressOK p.1.length c.1.length c.2

def count (w : Word) := (cDecoder.decode w).1.length

theorem mon_spec (z w : Word) : mon (z,w) = (read z.length w).isSome := by
  simp only [mon,read,gates_spec,address_spec]
  cases hc : canonical w with
  | false => simp
  | true =>
    cases he : parseGates z.length (cDecoder.decode w).1 with
    | none => simp
    | some d =>
      have hd := parse_length he
      rcases d with ⟨s,d⟩
      change s = _ at hd
      subst s
      simp [Option.isSome_bind]

theorem count_spec {z w : Word} {d : Parsed z.length} (h : read z.length w = some d) :
    count w = d.1 := by
  unfold read at h
  split at h
  · contradiction
  · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨c,hc,_,_,rfl⟩ := h
    exact (parse_length hc).symm

theorem countFP : ComputableInPolyTime count encBits encUnary := by
  have h := cDecoder.computableInPolyTime
  unfold cEnc at h
  exact (ComputableInPolyTime.length gEnc).comp h.fst'

theorem addressFP {α : Type} {enc : α ↪ Word} {n s : α → ℕ} {a : α → Address}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (ha : ComputableInPolyTime a enc aEnc) :
    ComputableInPolyTime (fun v => addressOK (n v) (s v) (a v)) enc encBool := by
  unfold aEnc at ha
  have h₁ := ha.fst'
  have h₂ := ha.snd'
  have h₃ := ComputableInPolyTime.unary_sub.comp (h₁.prod (.const 3))
  polytime [addressOK]

theorem gatesFP : ComputableInPolyTime (fun p : ℕ × List Gate => gatesOK p.1 p.2)
    (encProd encUnary (encList gEnc)) encBool := by
  have h := (ComputableInPolyTime.zipIdx gEnc).comp
    ((ComputableInPolyTime.listReverse gEnc).comp (.snd encUnary (encList gEnc)))
  apply ComputableInPolyTime.allWith (par := Prod.fst)
    (test := fun p : ℕ × Gate × ℕ =>
      addressOK p.1 p.2.2 p.2.1.2.1 && addressOK p.1 p.2.2 p.2.1.2.2)
    _ (.fst _ _) h
  have hn := ComputableInPolyTime.fst encUnary (encProd gEnc encUnary)
  have hg := ComputableInPolyTime.snd encUnary (encProd gEnc encUnary)
  have hw := hg.fst'
  unfold gEnc at hw
  have hl := addressFP hn hg.snd' hw.snd'.fst'
  have hr := addressFP hn hg.snd' hw.snd'.snd'
  polytime

theorem monFP : ComputableInPolyTime mon (encProd encBits encBits) encBool := by
  have hw := ComputableInPolyTime.snd encBits encBits
  have hn := Decoder.unary.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)
  have hc := cDecoder.computableInPolyTime.comp hw
  unfold cEnc at hc
  have h₁ := canonicalFP.comp hw
  have h₂ := gatesFP.comp (hn.prod hc.fst')
  have h₃ := addressFP hn (countFP.comp hw) hc.snd'
  unfold count at h₃
  polytime [mon]

end Encoding
end FeasibleLowerBounds
