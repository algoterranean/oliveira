module
public import FeasibleLowerBounds.Algorithm

/-! §6.5. Bounds on actual rows, occurrence lists, and integer widths for the materialized scans. -/

@[expose] public section

namespace FeasibleLowerBounds
open Finset


open Filter Cslib

variable {n r s P : ℕ}

theorem raw_rows {c : Net n s} (d : Table r P c) (hr : 2 ≤ r) (hp : 2 ≤ P)
    (op : Op) (x y : Wire n s) :
    (raw r (x.terms d.v) (y.terms d.v) op).card ≤ storage r (r*P)^2 := by
  have ha := Nat.mul_pos (show 0 < r by omega) (show 0 < P by omega)
  have hx := d.wire hr hp x
  have hy := d.wire hr hp y
  exact raw_size (family_size hx.links hx.bounded ha)
    (family_size hy.links hy.bounded ha) hr ha op

theorem key_count {F : Family} (h : Bounded n r F) :
    (keys F).length ≤ F.card * 2^r := by
  apply (CliqueColoring.flat_length (k := 2^r) ?_).trans
  · rw [rows,length_sort]
  · intro S hs
    rw [List.length_map,rows,length_sort,card_powerset]
    exact Nat.pow_le_pow_right (by decide) (h _ (mem_rows.mp hs)).2.1

def petals (r n : ℕ) := r^r * rounds r n
def entries (r n : ℕ) := n^(r+1) * storage r (width r n)^2
def requests (r n : ℕ) := entries r n * r^r
def bits (r n : ℕ) := (requests r n).size + (r^r).size * petals r n

def compiled (r n : ℕ) (fixed : VSet) (log : List Flower) :=
  CliqueColoring.compile r (log.map (request fixed (petals r n)))

theorem compiled_spec {c : Net n s} (d : Table r (petals r n+r) c)
    (hr : 2 ≤ r) (hs : s ≤ n^(r+1)) {fixed : VSet} (hf : fixed.card ≤ r) :
    (compiled r n fixed d.log).length ≤ requests r n ∧
      ∀ row ∈ compiled r n fixed d.log, CliqueColoring.good r r n (petals r n) row := by
  have ok : ∀ g ∈ d.log.map (request fixed (petals r n)),
      CliqueColoring.legal r n (petals r n) (ordered fixed) g := by
    intro g hg
    obtain ⟨f,hm,rfl⟩ := List.mem_map.mp hg
    exact (prepare (d.legal _ hm) hf).1
  refine ⟨?_,CliqueColoring.compile_good ok⟩
  apply (CliqueColoring.compile_length (by omega) ok).trans
  rw [List.length_map]
  exact Nat.mul_le_mul_right _ (d.length.trans (Nat.mul_le_mul_right _ hs))

theorem sum_map_bound {α : Type} {l : List α} {f : α → ℕ} {b : ℕ}
    (h : ∀ x ∈ l, f x ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih h.2) h.1

/-- Bound every candidate score, including colors that will be rejected. -/
theorem score_width {ds : List CliqueColoring.Request} (i : ℕ) (a : Color)
    (len : ds.length ≤ requests r n)
    (ok : ∀ d ∈ ds, CliqueColoring.good r r n (petals r n) d) :
    (CliqueColoring.score r r i a ds).size ≤ bits r n := by
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (sum_map_bound (b := (r^r)^petals r n) ?_)
  · unfold bits
    rw [pow_add,pow_mul]
    exact Nat.mul_lt_mul_of_lt_of_le (len.trans_lt (Nat.lt_size_self _))
      (Nat.pow_le_pow_left (Nat.lt_size_self _).le _) (by positivity)
  · intro d hd
    apply (CliqueColoring.times_le (b := r^r) (fun _ _ => Nat.sub_le _ _)).trans
    rw [(ok d hd).1]

theorem literal_count {ds : List CliqueColoring.Request}
    (len : ds.length ≤ requests r n)
    (ok : ∀ d ∈ ds, CliqueColoring.good r r n (petals r n) d) :
    ds.flatten.flatten.length ≤ requests r n * petals r n * r := by
  have h : ds.flatten.length ≤ ds.length * petals r n := by
    rw [List.length_flatten]
    exact sum_map_bound fun d hd => (ok _ hd).1.le
  rw [List.length_flatten]
  apply (sum_map_bound (b := r) ?_).trans
  · exact Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ len))
  · intro w hw
    obtain ⟨d,hd,hm⟩ := List.mem_flatten.mp hw
    exact ((ok d hd).2.1 _ hm).1

def positions (r n : ℕ) :=
  storage r (width r n)^2 * 2^r + entries r n + requests r n * petals r n * r +
    n^(r+1) + bits r n + n + 1

theorem polynomial_positions (r : ℕ) : PolynomiallyBounded (positions r) := by
  have hsize : PolynomiallyBounded Nat.size :=
    PolynomiallyBounded.id.mono (Eventually.of_forall fun _ => Nat.size_le.mpr Nat.lt_two_pow_self)
  have hp : PolynomiallyBounded (petals r) :=
    (PolynomiallyBounded.const _).mul ((PolynomiallyBounded.const _).mul hsize)
  have hw : PolynomiallyBounded (width r) :=
    (PolynomiallyBounded.const _).mul (hp.add (.const _))
  have hm : PolynomiallyBounded (fun n => storage r (width r n)^2) :=
    ((PolynomiallyBounded.const _).mul (hw.pow r)).pow 2
  have he : PolynomiallyBounded (entries r) := (PolynomiallyBounded.id.pow (r+1)).mul hm
  have hq : PolynomiallyBounded (requests r) := he.mul (.const _)
  have hb : PolynomiallyBounded (bits r) :=
    (hsize.comp hq).add ((PolynomiallyBounded.const _).mul hp)
  exact ((((((hm.mul (.const _)).add he).add ((hq.mul hp).mul (.const r))).add
    (PolynomiallyBounded.id.pow (r+1))).add hb).add .id).add (.const 1)

end FeasibleLowerBounds
