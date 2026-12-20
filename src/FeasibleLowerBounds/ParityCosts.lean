module
public import FeasibleLowerBounds.ParityRefuter

/-! Sizes of the explicit scan domains, signed logs and both integer scores in §5.4. -/

@[expose] public section

namespace FeasibleLowerBounds.Parity
open Finset

open CliqueColoring Signed

namespace Budget

theorem sum_le {α : Type} {l : List α} {f : α → ℕ} {cap : ℕ} (h : ∀ a ∈ l, f a ≤ cap) :
    (l.map f).sum ≤ l.length * cap := by
  have h' := List.sum_le_length_nsmul (l.map f) cap (by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact h a ha)
  simpa using h'

theorem block_score {b t : ℕ} (hb : 0 < b) {ds : List Word}
    (h : ∀ w ∈ ds, Blocks.Valid b t w) (i : ℕ) (a : Coloring) :
    Blocks.mass b i a ds ≤ ds.length * b^t := by
  apply sum_le
  intro w hw
  rw [← (h w hw).1]
  apply times_le
  intro x _
  unfold digit
  split_ifs <;> omega

theorem petal_score {r p : ℕ} {ds : List Request}
    (h : ∀ w ∈ ds, w.length ≤ p) (i : ℕ) (a : Coloring) :
    (score 2 r i a ds).size ≤ ds.length.size + r*p := by
  have e : score 2 r i a ds ≤ ds.length * 2^(r*p) := by
    apply sum_le
    intro w hw
    rw [pow_mul]
    exact (times_le (f := miss 2 r i a) (xs := w) (b := 2^r)
      (fun _ _ => Nat.sub_le _ _)).trans (Nat.pow_le_pow_right (by positivity) (h w hw))
  rw [Nat.size_le,pow_add]
  exact e.trans_lt (Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) le_rfl (by positivity))

/-- Charge a scan of all subset keys at each recorded step, and one
more for the terminal link check. Includes duplicate keys. -/
def inspections (F : Family) : List Step → ℕ
  | [] => (keys F).length
  | s::ss => (keys F).length + inspections (applyStep F s) ss

variable {r P : ℕ} {F G : Family} {U : VSet} {ss : List Step}

theorem key_count (h : Narrow U r F) : (keys F).length ≤ F.card * 2^r := by
  unfold keys
  apply (DAG.flat_bound _ _ (2^r) ?_).trans
  · simp [rows]
  intro S hs
  simp only [List.length_map,rows,length_sort,card_powerset]
  exact Nat.pow_le_pow_right (by decide) (h S (mem_rows.mp hs)).1

theorem inspect_le (hp : 2 ≤ P) (hf : Narrow U r F) (e : replay P F ss = some G) :
    inspections F ss ≤ (ss.length+1)*(F.card * 2^r) := by
  induction ss generalizing F with
  | nil => simpa [inspections] using key_count hf
  | cons a ss ih =>
    rw [replay] at e
    split at e
    · rename_i ha
      obtain ⟨hn,hc⟩ := update hp hf ha
      rw [inspections,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ((ih hn e).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc.le))) (key_count hf)
    · contradiction

open DAG Cslib

def rowsCap (ℓ r n : ℕ) := (n+2+n^ℓ)*2^r
def keysCap (ℓ r n : ℕ) := n^ℓ*((rowsCap ℓ r n+1)*(rowsCap ℓ r n*2^r))
def alternatives (ℓ r n : ℕ) := 2^r*((exponent ℓ+1)*n)
def petalBits (ℓ r n : ℕ) := n^exponent ℓ+r*alternatives ℓ r n
def events (r n : ℕ) := n^(r+1)
def blockCap (r n : ℕ) := events r n * events r n

/-- Per layer. Each key visit, block word evaluation and petal-literal
position in a child score is counted as one unit. The latter two include
all candidate child values for all coordinates. -/
def scans (ℓ r n : ℕ) :=
  keysCap ℓ r n + n*n*events r n + n*2*(n^exponent ℓ*alternatives ℓ r n*r)

theorem polynomial (ℓ r : ℕ) :
    PolynomiallyBounded (rowsCap ℓ r) ∧ PolynomiallyBounded (keysCap ℓ r) ∧
    PolynomiallyBounded (petalBits ℓ r) ∧ PolynomiallyBounded (blockCap r) ∧
    PolynomiallyBounded (scans ℓ r) := by
  have i := PolynomiallyBounded.id
  have c := PolynomiallyBounded.const
  have h := (((i.add (c 2)).add (i.pow ℓ)).mul (c (2^r)))
  have k := (i.pow ℓ).mul ((h.add (c 1)).mul (h.mul (c (2^r))))
  have v := i.pow (exponent ℓ)
  have p := (c (2^r)).mul ((c (exponent ℓ+1)).mul i)
  have e := i.pow (r+1)
  exact ⟨h,k,v.add ((c r).mul p),e.mul e,
    (k.add ((i.mul i).mul e)).add ((i.mul (c 2)).mul ((v.mul p).mul (c r)))⟩

section
variable (C : DAG) (n d r u : ℕ) (s : State)
local notation "D" => C.record n d r u s
local notation "F" => C.raw s.preset s.support n d

def visits := ((List.range C.gates.length).map fun i =>
  inspections (F i) ((D).atGate i).steps).sum

theorem visit_bound (hr : 0 < r) (h : C.Invariant n d r s) (hc : C.Ordered n)
    {ℓ : ℕ} (hs : C.gates.length ≤ n^ℓ) :
    visits C n d r u s ≤ keysCap ℓ r n := by
  unfold visits keysCap
  apply (sum_le (cap := (rowsCap ℓ r n+1)*(rowsCap ℓ r n*2^r)) ?_).trans
  · rw [List.length_range]; exact Nat.mul_le_mul_right _ hs
  intro i hi
  have hn := raw_narrow h i
  have hp := plenty hr u
  have hv := verified hr hp hn
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hm : (F i).card ≤ rowsCap ℓ r n :=
    (raw_card h hc (mem_range.mpr (List.mem_range.mp hi))).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left hs _))
  have hg := (gate_log C n d r u s hr h i).length
  have hl := (Nat.le_add_right _ _).trans (hg.trans hm)
  exact (inspect_le hp hn hv.1).trans (Nat.mul_le_mul (Nat.succ_le_succ hl)
    (Nat.mul_le_mul_right _ hm))

end

section
variable (C : DAG) (n d r ℓ : ℕ) (s : State)
local notation "u" => DAG.rounds ℓ n
local notation "b" => s.active.card.sqrt
local notation "D" => C.record n d r u s

def words := (D).sets.flatMap (Blocks.listFor s.active b (r+1))
def requests := (D).steps.map (Signed.request ((D).keep r s) (2^r*u))

local notation "W" => words C n d r ℓ s
local notation "R" => requests C n d r ℓ s

def work :=
  visits C n d r u s + b*b*(W).length + n*2*((R).length*(2^r*u)*r)

structure Within : Prop where
  steps : (D).steps.length ≤ n^exponent ℓ
  eventCount : (W).length ≤ events r n
  score1 : ∀ i a, Blocks.mass b i a W ≤ blockCap r n
  score2 : ∀ i a, (score 2 r i a R).size ≤ petalBits ℓ r n
  scans_le : work C n d r ℓ s ≤ scans ℓ r n

theorem account (hr : 0 < r) (h : C.Invariant n d r s) (hc : C.Ordered n)
    (hs : C.gates.length ≤ n^ℓ) (hv : volume n C.gates.length r ≤ n^exponent ℓ)
    (hb : Space n C.gates.length r u b) : Within C n d r ℓ s := by
  have hn : s.active.card ≤ n := (card_le_card h.sub).trans (card_range n).le
  have hx : b ≤ n := (Nat.sqrt_le_self _).trans hn
  have hlogs := count_logs C n d r u s hr h hc
  have hl : (D).steps.length ≤ n^exponent ℓ := by
    have ht := hlogs.trans hv
    simp only [Record.sets,List.length_append,List.length_map] at ht
    exact (Nat.le_add_right _ _).trans ht
  have he : (W).length ≤ events r n := by
    apply (flat_bound _ _ (supportBound r u ^ (r+1)) ?_).trans
    · exact ((Nat.mul_le_mul_right _ hlogs).trans hb.sparse.le).trans (Nat.pow_le_pow_left hx _)
    intro S hm
    exact (Blocks.count (Nat.sqrt_le _) S).trans ((Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (set_bound C n d r u s hr h S hm) _))
  have hp : 2^r*u ≤ alternatives ℓ r n := Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.size_le.mpr Nat.lt_two_pow_self))
  have hR : (R).length ≤ n^exponent ℓ := by simpa [requests] using hl
  refine ⟨hl,he,?_,?_,?_⟩
  · intro i a
    apply (block_score hb.positive ?_ i a).trans (Nat.mul_le_mul he (Nat.pow_le_pow_left hx _))
    intro w hw
    obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp hw
    exact Blocks.listed hb.positive hw
  · intro i a
    have hw : ∀ w ∈ R, w.length ≤ 2^r*u := by
      intro w hw
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
      simp [Signed.request]
    exact (petal_score (r := r) hw i a).trans (Nat.add_le_add
      ((Nat.size_le.mpr Nat.lt_two_pow_self).trans hR) (Nat.mul_le_mul_left _ hp))
  · exact Nat.add_le_add (Nat.add_le_add (visit_bound C n d r u s hr h hc hs)
      (Nat.mul_le_mul (Nat.mul_le_mul hx hx) he))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR hp)))

end

open Filter

theorem all_layers (d ℓ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ C : DAG, C.Ordered n → C.gates.length ≤ n^ℓ →
      ∀ j < d, Within C n j (rank d ℓ) ℓ (C.iterate n (rank d ℓ) (DAG.rounds ℓ n) j) := by
  filter_upwards [eventually_space d ℓ 0,eventually_ge_atTop (4*2^rank d ℓ+1)]
    with n hb hn C hc hs j hj
  have hr := (cut_spec d ℓ).1
  have ha := hb.2 _ hs
  obtain ⟨h,e⟩ := layers hc hr (d := j) (u := DAG.rounds ℓ n) (fun i hi => ha i (hi.trans hj))
  apply account C n j _ ℓ _ hr h hc hs (volume_le _ _ _ _ hn hs)
  rw [e]
  exact ha _ hj

end Budget

end FeasibleLowerBounds.Parity
