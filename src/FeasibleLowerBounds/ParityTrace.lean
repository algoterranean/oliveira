module
public import FeasibleLowerBounds.ParityFrame

/-! An executable proof certificate for the whole parity or MOD q refutation, verified by replay from the input. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

namespace DAG
namespace Trace

variable (C : DAG) (n r u : ℕ)

/-- Last layer first. The recursive call always checks the earlier layers. -/
def emit : ℕ → List Frame
  | 0 => []
  | j+1 => Frame.emit C n j r u (C.iterate n r u j) :: emit j

def replay : ℕ → List Frame → Option State
  | 0, [] => some (start n)
  | j+1, L::ls => Option.bind (replay j ls) fun s =>
    if L.Valid C n j r u s then some (L.result n s) else none
  | _, _ => none

theorem sound (hc : C.Ordered n) (hr : 0 < r) {d : ℕ} {ls : List Frame} {s : State}
    (he : replay C n r u d ls = some s) :
    C.Invariant n d r s ∧ s.active.card = roots n d := by
  induction d generalizing ls s with
  | zero =>
    cases ls <;> simp only [replay,Option.some.injEq,reduceCtorEq] at he
    subst s
    exact ⟨initial C n hr,card_range _⟩
  | succ j ih =>
    cases ls with
    | nil => contradiction
    | cons L ls =>
      simp only [replay,Option.bind_eq_some_iff] at he
      obtain ⟨t,ht,hv⟩ := he
      obtain ⟨h,he⟩ := ih ht
      split at hv
      · rename_i ha
        obtain rfl := Option.some.inj hv
        obtain ⟨hi,hc'⟩ := L.sound C n j r u t hr hc h ha
        exact ⟨hi,hc'.trans (congrArg Nat.sqrt he)⟩
      contradiction

theorem complete (hc : C.Ordered n) (hr : 0 < r) {d : ℕ}
    (hb : ∀ j < d, Space n C.gates.length r u (roots n (j+1))) :
    replay C n r u d (emit C n r u d) = some (C.iterate n r u d) := by
  induction d with
  | zero => rfl
  | succ j ih =>
    have ht := fun i (hi : i < j) => hb i (Nat.lt_succ_of_lt hi)
    obtain ⟨h,he⟩ := layers hc hr ht
    have sp := hb j (by omega)
    rw [roots,← he] at sp
    simp only [emit,replay,ih ht,Option.bind,
      ite_eq_left (Frame.complete C n j r u _ hr hc h sp),
      Frame.result_emit _ _ _ _ _ _ h.sub]
    rfl

variable (d q : ℕ) (flip : Bool)

def extract (s : State) :=
  let x := base s
  if C.val n d C.output x = target q n flip x then alt s n q C.output else x

/-- The guard suffices for soundness at *any* size, with no gate-count,
asymptotic or score assumptions on the party supplying the trace. -/
def verify (ls : List Frame) (y : List Bool) : Bool :=
  decide (C.Valid n d ∧ 0 < r ∧ 2 ≤ q ∧ r + (q-1) ≤ roots n d) &&
    match replay C n r u d ls with
    | none => false
    | some s => decide (y = write n (extract C n d q flip s))

theorem verified {ls : List Frame} {y : List Bool} (h : verify C n r u d q flip ls y = true) :
    y.length = n ∧ C.eval n (read y) ≠ target q n flip (read y) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hr,hq,hs⟩,he⟩ := h
  split at he
  · contradiction
  rename_i s ht
  obtain rfl := of_decide_eq_true he
  have hg := roundtrip n (extract C n d q flip s)
  refine ⟨by simp [write],?_⟩
  rw [eval,val_congr C _ _ _ hg,target_congr _ _ _ hg]
  obtain ⟨hi,hsize⟩ := sound C n r u hc.1 hr ht
  obtain ⟨same,diff⟩ := pair hi hc.1.1 hq (hsize.symm ▸ hs)
  rw [← eval,eval_eq hc]
  dsimp only [extract]
  split
  · rename_i hm
    rw [← same,hm]
    cases flip <;> simpa [target] using diff
  · assumption

structure Certificate where
  layers : List Frame
  bits : List Bool

def produce (z : List Bool) (ℓ : ℕ) : Certificate :=
  if C.Valid z.length d ∧ C.gates.length ≤ z.length^ℓ then
    ⟨emit C z.length (rank d ℓ) (rounds ℓ z.length) d,C.refute z d ℓ q flip⟩
  else ⟨[],List.replicate z.length false⟩

open Filter

theorem accepted (ℓ : ℕ) (hq : 2 ≤ q) :
    ∃ N : ℕ, ∀ z : List Bool, N ≤ z.length → ∀ G : DAG, G.Valid z.length d →
      G.gates.length ≤ z.length^ℓ →
      let out := produce G d q flip z ℓ
      verify G z.length (rank d ℓ) (rounds ℓ z.length) d q flip out.layers out.bits = true := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_space d ℓ (q-1))
  refine ⟨N,fun z hz G hc hs => ?_⟩
  obtain ⟨he,hb⟩ := hN z.length hz
  have hr := (cut_spec d ℓ).1
  have ht := complete G z.length _ _ hc.1 hr (hb _ hs)
  simp only [produce,refute,ite_eq_left (And.intro hc hs),verify,ht,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hc,hr,hq,he⟩,rfl⟩

end Trace
end DAG

end FeasibleLowerBounds.Parity
