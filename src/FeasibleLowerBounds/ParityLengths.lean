module
public import FeasibleLowerBounds.ParityBinary
public import FeasibleLowerBounds.ParityCosts

/-! Explicit polynomial bit bounds for circuits and for every accepted full trace under the gate cap. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace Binary
namespace Size
open Codec Signed DAG Cslib

def seq (n b : ℕ) := n+1+n*b
def mask (n : ℕ) := seq n (n+1)

@[simp] theorem numeral (n : ℕ) : (number.put n).length = n+1 := by
  change (unary n).length = n+1
  induction n <;> simp_all [unary]

theorem list_bound {α : Type} (c : Codec α) (xs : List α) {m b : ℕ}
    (h : xs.length ≤ m) (hb : ∀ x ∈ xs, (c.put x).length ≤ b) :
    (c.list.put xs).length ≤ seq m b := by
  change (number.put xs.length ++ xs.flatMap c.put).length ≤ _
  rw [List.length_append,numeral]
  exact Nat.add_le_add (Nat.succ_le_succ h) ((flat_bound _ _ b hb).trans (Nat.mul_le_mul_right b h))

theorem bits {n : ℕ} {bs : BitString} (h : bs.length = n) :
    (bit.list.put bs).length ≤ seq n 1 := list_bound bit bs h.le (fun _ _ => le_rfl)

theorem set_le {n : ℕ} {S : VSet} (h : S ⊆ range n) : (Codec.set.put S).length ≤ mask n := by
  apply list_bound number (ordered S)
  · simpa [ordered] using card_le_card h
  intro x hx
  rw [numeral]
  exact Nat.succ_le_succ (mem_range.mp (h ((mem_sort _).mp hx))).le

theorem family_le {n m r : ℕ} {F : Family} {U : VSet} (hu : U ⊆ range n)
    (h : Narrow U r F) (hc : F.card ≤ m) : (family.put F).length ≤ seq m (mask (2*n)) := by
  apply list_bound Codec.set (rows F)
  · simpa [rows] using hc
  intro S hs
  apply set_le
  intro i hi
  have hx := mem_range.mp (hu ((h S (mem_rows.mp hs)).2.1 (mem_image_of_mem (· / 2) hi)))
  exact mem_range.mpr (by omega)

def circuitCap (ℓ n : ℕ) := seq (n^ℓ) (mask (n+2+n^ℓ)+2) + (n+2+n^ℓ+1)

theorem gate_le {n : ℕ} {g : Gate} (h : g.inputs ⊆ range n) :
    (gate.put g).length ≤ mask n+2 := by
  cases g with
  | any S | all S =>
    change S ⊆ range n at h
    simpa [Codec.gate] using set_le h
  | neg i =>
    have hi := mem_range.mp (h (mem_singleton_self i))
    change (true :: number.put i).length ≤ _
    rw [List.length_cons,numeral]
    unfold mask seq
    omega

theorem circuit_le {n ℓ : ℕ} {C : DAG} (h : C.Ordered n) (hs : C.gates.length ≤ n^ℓ) :
    (circuit.put C).length ≤ circuitCap ℓ n := by
  change (gate.list.put C.gates ++ number.put C.output).length ≤ _
  rw [List.length_append,numeral]
  have hx := h.1
  unfold limit at hx
  apply Nat.add_le_add _ (show C.output+1 ≤ n+2+n^ℓ+1 by omega)
  apply list_bound gate C.gates hs
  intro g hg
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
  have hh := h.2 j (mem_range.mpr hj)
  simp only [DAG.gate,List.getElem?_eq_getElem hj,Option.getD_some] at hh
  exact gate_le (hh.trans (range_mono (by omega)))

def stepCap (n P : ℕ) := mask (2*n)+seq P (mask (2*n))
def logCap (n m P : ℕ) := seq m (mask (2*n))+seq m (stepCap n P)
def frameCap (n s m P : ℕ) := seq s (logCap n m P)+(mask n+seq n 1)
def bound (ℓ r n : ℕ) := petalsNeeded r ((exponent ℓ+1)*n)
def layerCap (ℓ r n : ℕ) := frameCap n (n^ℓ) (Budget.rowsCap ℓ r n) (bound ℓ r n)
def traceCap (d ℓ r n : ℕ) := seq d (layerCap ℓ r n)+seq n 1

variable {n d ℓ r u P m : ℕ} {s : State} {C : DAG}

theorem step_le {a : Step} {U : VSet} (hu : U ⊆ range n)
    (hp : 2 ≤ P) (h : Signed.Legal U r P a) {B : ℕ} (hb : P ≤ B) :
    (step.put a).length ≤ stepCap n B := by
  change (Codec.set.put a.key ++ family.put a.group).length ≤ _
  rw [List.length_append]
  have hg := h.2.2.1
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < a.group.card by omega)
  have hf := fit_sub (h.1 T ht) (h.2.2.2.1 T ht).1
  apply Nat.add_le_add _ (family_le hu h.1 (hg.le.trans hb))
  apply set_le
  intro i hi
  have := mem_range.mp (hu (hf.2.1 (mem_image_of_mem (· / 2) hi)))
  exact mem_range.mpr (by omega)

theorem log_le {l : Log} {U : VSet} {F : Family} (hu : U ⊆ range n)
    (hp : 2 ≤ P) (h : Signed.Correct U r P F l) (hc : F.card ≤ m) {B : ℕ} (hb : P ≤ B) :
    (log.put l).length ≤ logCap n m B := by
  change (family.put l.out ++ step.list.put l.steps).length ≤ _
  rw [List.length_append]
  have hi := h.length.trans hc
  exact Nat.add_le_add (family_le hu h.narrow (by omega))
    (list_bound step l.steps (by omega) fun a ha => step_le hu hp (h.valid a ha) hb)

theorem frame_le {L : Frame} (hr : 0 < r) (hc : C.Ordered n) (hs : C.gates.length ≤ n^ℓ)
    (h : C.Invariant n d r s) (hv : L.Valid C n d r (DAG.rounds ℓ n) s) :
    (frame.put L).length ≤ layerCap ℓ r n := by
  change (log.list.put L.logs ++ (Codec.set.put L.keep ++ bit.list.put L.bits)).length ≤ _
  rw [List.length_append,List.length_append]
  obtain ⟨hw,hl,hk,_,ha⟩ := hv
  apply Nat.add_le_add _ (Nat.add_le_add (set_le (hk.trans h.sub)) (bits hw))
  apply list_bound log L.logs (hl.le.trans hs)
  intro l hm
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
  have hj := mem_range.mpr (hi.trans_le hl.le)
  have he := (ha i hj).1
  simp only [Frame.get,List.getElem?_eq_getElem hi,Option.getD_some] at he
  have hp := plenty hr (DAG.rounds ℓ n)
  apply log_le h.sub hp (checked hp (raw_narrow h i) he)
  · exact (raw_card h hc hj).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hs _))
  · exact Nat.succ_le_succ (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.size_le.mpr Nat.lt_two_pow_self))) _)

theorem replay_le {ls : List Frame} (hr : 0 < r) (hc : C.Ordered n)
    (hs : C.gates.length ≤ n^ℓ) (h : Trace.replay C n r (DAG.rounds ℓ n) d ls = some s) :
    ls.length = d ∧ ∀ L ∈ ls, (frame.put L).length ≤ layerCap ℓ r n := by
  induction d generalizing ls s with
  | zero =>
    cases ls
    · simp
    contradiction
  | succ j ih =>
    cases ls with
    | nil => contradiction
    | cons L ls =>
      simp only [Trace.replay,Option.bind_eq_some_iff] at h
      obtain ⟨t,ht,hv⟩ := h
      obtain ⟨hl,hf⟩ := ih ht
      split at hv
      · rename_i ha
        have hi := (Trace.sound C n r _ hc hr ht).1
        rw [List.length_cons,hl,List.forall_mem_cons]
        exact ⟨rfl,frame_le hr hc hs hi ha,hf⟩
      contradiction

theorem trace_le {q : ℕ} {flip : Bool} {L : Trace.Certificate}
    (hs : C.gates.length ≤ n^ℓ)
    (h : Trace.verify C n r (DAG.rounds ℓ n) d q flip L.layers L.bits = true) :
    (Codec.trace.put L).length ≤ traceCap d ℓ r n := by
  have hw := (Trace.verified _ _ _ _ _ _ _ h).1
  simp only [Trace.verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hr,_⟩,he⟩ := h
  split at he
  · contradiction
  rename_i s ht
  have hl := replay_le hr hc.1 hs ht
  change (frame.list.put L.layers ++ bit.list.put L.bits).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (list_bound _ _ hl.1.le hl.2) (bits hw)

theorem seq_poly {f g : ℕ → ℕ} (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => seq (f n) (g n)) :=
  (hf.add (PolynomiallyBounded.const 1)).add (hf.mul hg)

theorem mask_poly {f : ℕ → ℕ} (h : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => mask (f n)) :=
  seq_poly h (h.add (PolynomiallyBounded.const 1))

theorem polynomial (d ℓ r : ℕ) : PolynomiallyBounded (circuitCap ℓ) ∧
    PolynomiallyBounded (traceCap d ℓ r) := by
  have i := PolynomiallyBounded.id
  have c := PolynomiallyBounded.const
  have s := i.pow ℓ
  have x := (i.add (c 2)).add s
  have y := mask_poly ((c 2).mul i)
  have b := (((c (2^r)).mul ((c (exponent ℓ+1)).mul i)).add (c r)).add (c 1)
  have e := y.add (seq_poly b y)
  have m := (Budget.polynomial ℓ r).1
  have l := (seq_poly m y).add (seq_poly m e)
  have w := seq_poly i (c 1)
  have f := (seq_poly s l).add ((mask_poly i).add w)
  exact ⟨(seq_poly s ((mask_poly x).add (c 2))).add (x.add (c 1)),
    (seq_poly (c d) f).add w⟩

end Size
end Binary

end FeasibleLowerBounds.Parity
