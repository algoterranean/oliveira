module
public import FeasibleLowerBounds.ParityCertified

/-! Ignore NOT chains in the input depth measure. Cancel adjacent NOT gates by copying the earlier gate at the same position. This retains sharing and the gate count. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace DAG
variable (C : DAG) (n : ℕ)

/-- A bound on the number of AND/OR gates on every path to wire i.
NOT gates preserve this bound. -/
inductive Depth : ℕ → ℕ → Prop
  | input {d i} (h : i < n+2) : Depth d i
  | neg {d i j} (hi : n+2 ≤ i) (e : C.gate (i-(n+2)) = .neg j)
      (prev : Depth d j) : Depth d i
  | logic {d i} (hi : n+2 ≤ i) (e : ∀ j, C.gate (i-(n+2)) ≠ .neg j)
      (prev : ∀ j ∈ (C.gate (i-(n+2))).inputs, Depth d j) : Depth (d+1) i

def AC (d : ℕ) := C.Ordered n ∧ ∀ i < C.limit n, C.Depth n d i

/-- Evaluate only the unary chain. A copied source uses a one-input OR. -/
def lower (i : ℕ) : Gate :=
  if i < n+2 then .any {i}
  else
    let g := C.gate (i-(n+2))
    match g with
    | .neg j =>
      if j < n+2 then g
      else
        match C.gate (j-(n+2)) with
        | .neg k => if _ : k < i then lower k else g
        | _ => g
    | _ => g
termination_by i

def normalize : DAG :=
  ⟨(List.range C.gates.length).map (fun j => C.lower n (n+2+j)),C.output⟩

@[simp] theorem length_normal : (C.normalize n).gates.length = C.gates.length := by
  simp [normalize]

@[simp] theorem limit_normal : (C.normalize n).limit n = C.limit n := by
  simp [limit]

variable {C n} {i j k : ℕ}

theorem earlier (hc : C.Ordered n) (hi : n+2 ≤ i) (hl : i < C.limit n)
    (hm : j ∈ (C.gate (i-(n+2))).inputs) : j < i := by
  unfold limit at hl
  have h := mem_range.mp (hc.2 _ (mem_range.mpr (show i-(n+2) < C.gates.length by omega)) hm)
  omega

theorem lower_double (hi : n+2 ≤ i) (hj : n+2 ≤ j) (hk : k < i)
    (e : C.gate (i-(n+2)) = .neg j) (e' : C.gate (j-(n+2)) = .neg k) :
    C.lower n i = C.lower n k := by
  rw [lower]
  simp [Nat.not_lt.mpr hi,e,Nat.not_lt.mpr hj,e',hk]

theorem lower_cases (hi : n+2 ≤ i) (C : DAG) :
    C.lower n i = C.gate (i-(n+2)) ∨
      ∃ j k, n+2 ≤ j ∧ k < i ∧ C.gate (i-(n+2)) = .neg j ∧
        C.gate (j-(n+2)) = .neg k ∧ C.lower n i = C.lower n k := by
  cases h : C.gate (i-(n+2)) with
  | any _ | all _ => left; rw [lower]; simp [Nat.not_lt.mpr hi,h]
  | neg j =>
    by_cases hj : j < n+2
    · left; rw [lower]; simp [Nat.not_lt.mpr hi,h,hj]
    cases e : C.gate (j-(n+2)) with
    | any _ | all _ => left; rw [lower]; simp [Nat.not_lt.mpr hi,h,hj,e]
    | neg k =>
      by_cases hk : k < i
      · exact .inr ⟨j,k,by omega,hk,rfl,e,lower_double hi (by omega) hk h e⟩
      left; rw [lower]; simp [Nat.not_lt.mpr hi,h,hj,e,hk]

theorem normal_gate (hi : n+2 ≤ i) (hl : i < C.limit n) :
    (C.normalize n).gate (i-(n+2)) = C.lower n i := by
  unfold limit at hl
  have hm : i-(n+2) < C.gates.length := by omega
  simp [gate,normalize,List.getElem?_range hm,Nat.add_sub_of_le hi]

theorem lower_lt (hc : C.Ordered n) (hi : n+2 ≤ i) (hl : i < C.limit n) :
    ∀ j ∈ (C.lower n i).inputs, j < i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lower_cases hi C with e|⟨j,k,hj,hk,_,_,e⟩
    · rw [e]; exact fun _ hm => earlier hc hi hl hm
    rw [e]
    by_cases hv : k < n+2
    · rw [lower,ite_eq_left hv]
      simpa [Gate.inputs] using hk
    exact fun a ha => (ih k hk (by omega) (hk.trans hl) _ ha).trans hk

theorem normal_ordered (hc : C.Ordered n) : (C.normalize n).Ordered n := by
  refine ⟨by rw [limit_normal]; exact hc.1,?_⟩
  intro j hj
  rw [length_normal] at hj
  have hl : n+2+j < C.limit n := Nat.add_lt_add_left (mem_range.mp hj) _
  have e := normal_gate (Nat.le_add_right _ _) hl
  rw [Nat.add_sub_cancel_left] at e
  rw [e]
  exact fun i hm => mem_range.mpr (lower_lt hc (by omega) hl i hm)

def wire (C : DAG) (n : ℕ) (x : Bits) : Bits := fun i => C.val n C.gates.length i x

theorem wire_spec (hc : C.Ordered n) (hl : i < C.limit n) (x : Bits) :
    C.wire n x i = if i < n+2 then source n i x else
      (C.gate (i-(n+2))).eval (C.wire n x) := by
  have e := C.stable n _ i x (enough_depth hc _ _ hl hl) 1
  exact e.symm

theorem lower_eval (hc : C.Ordered n) (hl : i < C.limit n) (x : Bits) :
    (C.lower n i).eval (C.wire n x) = C.wire n x i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < n+2
    · rw [lower,ite_eq_left hi]
      simp [Gate.eval,Gate.inputs,Gate.finish,Gate.polarity]
    have hw := wire_spec hc hl x
    rw [ite_eq_right hi] at hw
    rcases lower_cases (Nat.le_of_not_gt hi) C with e|⟨j,k,hj,hk,h₁,h₂,e⟩
    · rw [e]; exact hw.symm
    have hlt := earlier (j := j) hc (by omega) hl (by simp [h₁,Gate.inputs])
    have hj' := wire_spec hc (hlt.trans hl) x
    rw [ite_eq_right (Nat.not_lt.mpr hj),h₂,neg_spec] at hj'
    rw [e,ih _ hk (hk.trans hl),hw,h₁,neg_spec,hj',Bool.not_not]

theorem wire_eq (hc : C.Ordered n) (hl : i < C.limit n) (x : Bits) :
    (C.normalize n).wire n x i = C.wire n x i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have e := wire_spec (i := i) (normal_ordered hc) (by rwa [limit_normal]) x
    rw [e]
    split
    · rename_i hi
      exact ((wire_spec hc hl x).trans (ite_eq_left hi)).symm
    rename_i hi
    rw [normal_gate (Nat.le_of_not_gt hi) hl,← lower_eval hc hl x]
    unfold Gate.eval
    congr 2
    apply propext
    exact exists_congr fun j => and_congr_right fun hj => by
      have h := lower_lt hc (Nat.le_of_not_gt hi) hl j hj
      rw [ih j h (h.trans hl)]

theorem eval_normal (hc : C.Ordered n) (x : Bits) :
    (C.normalize n).eval n x = C.eval n x := wire_eq hc hc.1 x

def Plain (C : DAG) (n i : ℕ) := n+2 ≤ i → ∀ j, C.gate (i-(n+2)) ≠ .neg j

theorem ready_source (G : DAG) (hi : i < n+2) (k : ℕ) : G.ready n k i = true := by
  cases k <;> simp [ready,hi]

theorem normal_next (hi : n+2 ≤ i) (hl : i < C.limit n) :
    (C.normalize n).ready n (k+1) i = true ↔
    ∀ u ∈ (C.lower n i).inputs, (C.normalize n).ready n k u = true := by
  simp [ready,Nat.not_lt.mpr hi,normal_gate hi hl,ordered]

theorem single_neg (hc : C.Ordered n) (hi : n+2 ≤ i) (hl : i < C.limit n)
    (e : C.gate (i-(n+2)) = .neg j) (hp : C.Plain n j) :
    j < i ∧ (C.lower n i).inputs = {j} := by
  refine ⟨earlier hc hi hl (by simp [e,Gate.inputs]),?_⟩
  rcases lower_cases hi C with h|⟨a,b,ha,_,h,h',_⟩
  · simp [h,e,Gate.inputs]
  obtain rfl := Gate.neg.inj (e.symm.trans h)
  exact (hp ha _ h').elim

theorem contracted (hi : n+2 ≤ i) (hl : i < C.limit n) (hj : j < i)
    (e : C.lower n i = C.lower n j)
    (h : (C.normalize n).ready n (k+1) j = true) :
    (C.normalize n).ready n (k+1) i = true := by
  rw [normal_next hi hl,e]
  by_cases hx : j < n+2
  · rw [lower,ite_eq_left hx]
    simp [Gate.inputs,ready_source _ hx]
  exact (normal_next (Nat.le_of_not_gt hx) (hj.trans hl)).mp h

theorem neg_child {d : ℕ} (hj : n+2 ≤ j) (e : C.gate (j-(n+2)) = .neg k)
    (h : C.Depth n d j) : C.Depth n d k := by
  cases h with
  | input => omega
  | logic _ g _ => exact (g _ e).elim
  | neg _ g prev => cases Gate.neg.inj (e.symm.trans g); exact prev

theorem depth_ready (hc : C.Ordered n) (hl : i < C.limit n) {d : ℕ} (h : C.Depth n d i)
    (hb : 2*d < k ∨ (2*d ≤ k ∧ C.Plain n i)) : (C.normalize n).ready n k i = true := by
  induction i using Nat.strong_induction_on generalizing d k with
  | ind i ih =>
    cases h with
    | input hi => exact ready_source _ hi _
    | @logic d _ hi e prev =>
      cases k with
      | zero => omega
      | succ k =>
        rw [normal_next hi hl]
        rcases lower_cases hi C with he|⟨_,_,_,_,he,_⟩
        · rw [he]
          intro u hu
          have ht := earlier hc hi hl hu
          exact ih u ht (ht.trans hl) (prev _ hu) (.inl (by omega))
        exact (e _ he).elim
    | @neg d _ j hi e prev =>
      have hlt : 2*d < k := hb.resolve_right fun h => h.2 hi _ e
      cases k with
      | zero => omega
      | succ k =>
        by_cases hp : C.Plain n j
        · obtain ⟨hj,he⟩ := single_neg hc hi hl e hp
          rw [normal_next hi hl,he]
          simpa using ih j hj (hj.trans hl) prev (k := k) (.inr ⟨by omega,hp⟩)
        unfold Plain at hp
        push Not at hp
        obtain ⟨hj,a,ha⟩ := hp
        have hji := earlier (j := j) hc hi hl (by simp [e,Gate.inputs])
        have hai := (earlier (j := a) hc hj (hji.trans hl) (by simp [ha,Gate.inputs])).trans hji
        exact contracted hi hl hai (lower_double hi hj hai e ha)
          (ih a hai (hai.trans hl) (neg_child hj ha prev) (.inl hlt))

theorem normalize_valid {d : ℕ} (h : C.AC n d) : (C.normalize n).Valid n (2*d+1) := by
  refine ⟨normal_ordered h.1,fun i hi => ?_⟩
  rw [limit_normal,mem_range] at hi
  exact depth_ready h.1 hi (h.2 i hi) (.inl (by omega))

end DAG

namespace Binary
open DAG

def acRefuter (d ℓ q : ℕ) (flip : Bool) (z c : BitString) : BitString × BitString :=
  let zero := (List.replicate z.length false,[])
  match strict Codec.circuit c with
  | none => zero
  | some G =>
    if G.Ordered z.length then
      construct (2*d+1) ℓ q flip z (Codec.circuit.put (G.normalize z.length))
    else zero

/-- The input depth counts only AND and OR. Certificates refer to the
normalized graph. The disagreement is for the original graph. -/
theorem ac_correct (d ℓ q : ℕ) (flip : Bool) (hq : 2 ≤ q) :
    ∃ N : ℕ, ∀ z : BitString, N ≤ z.length → ∀ G : DAG, G.AC z.length d →
      G.gates.length ≤ z.length^ℓ →
      let n := z.length
      let D := 2*d+1
      let r := rank D ℓ
      let c := Codec.circuit.put G
      let out := acRefuter d ℓ q flip z c
      c.length ≤ Size.circuitCap ℓ n ∧ out.2.length ≤ Size.traceCap D ℓ r n ∧
      out.1.length = n ∧ G.eval n (read out.1) ≠ target q n flip (read out.1) ∧
      check n r (DAG.rounds ℓ n) D q flip (Codec.circuit.put (G.normalize n)) out.2 = true := by
  obtain ⟨N,hN⟩ := certified (2*d+1) ℓ q flip hq
  refine ⟨N,fun z hz G hc hs => ?_⟩
  have e := hN z hz _ (normalize_valid hc) (by simpa using hs)
  dsimp only at e ⊢
  rw [eval_normal hc.1] at e
  simp only [acRefuter,(strict_iff ..).mpr (rfl : Codec.circuit.put G = _),ite_eq_left hc.1]
  exact ⟨Size.circuit_le hc.1 hs,e.2⟩

end Binary

end FeasibleLowerBounds.Parity
