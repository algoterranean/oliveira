module
public import Std

@[expose] public section

/-!
Adapted from experiments/tensor_pv1/CliqueColoring.lean.
The negative test in the fixed-k clique argument. A word is a list of
(vertex, color) requirements on distinct vertices. A request is a list of
words on pairwise disjoint supports, at least one of which must be realized.
Different requests can overlap arbitrarily. The greedy coloring theorem below
uses only natural numbers. This is a Lean proof of the combinatorial part,
not a formal derivation in Cook's theory.
-/
namespace CliqueColoring
set_option autoImplicit false

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem totals_eq {f g : Nat → Nat} {q : Nat} (h : ∀ i < q, f i = g i) :
    total f q = total g q := by
  induction q with
  | zero => rfl
  | succ n ih =>
    rw [total, total, h n (by omega), ih (fun i hi => h i (by omega))]

theorem total_const (n c : Nat) : total (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [total]
  | succ _ ih => simp only [total, ih, Nat.succ_mul]

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total (fun c => f c + g c) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [total, ih]; omega

theorem total_mul (n a : Nat) (f : Nat → Nat) :
    total (fun c => a * f c) n = a * total f n := by
  induction n with
  | zero => simp [total]
  | succ _ ih => simp only [total, ih, Nat.left_distrib]

theorem total_one (n b q : Nat) :
    total (fun c => if c = b then q else 0) n = if b < n then q else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    by_cases h : n = b
    · subst n; simp
    · simp [h, show (b < n+1) = (b < n) from propext (by omega)]

def times {α : Type} (f : α → Nat) : List α → Nat
  | [] => 1
  | a :: xs => f a * times f xs

theorem times_congr {α : Type} {f g : α → Nat} {xs : List α}
    (h : ∀ a ∈ xs, f a = g a) : times f xs = times g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [times, times, h.1, ih h.2]

theorem times_le {α : Type} {f : α → Nat} {xs : List α} {b : Nat}
    (h : ∀ a ∈ xs, f a ≤ b) : times f xs ≤ b ^ xs.length := by
  induction xs with
  | nil => simp [times]
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [times, List.length_cons, Nat.pow_succ, Nat.mul_comm _ b]
    exact Nat.mul_le_mul h.1 (ih h.2)

theorem times_const {α : Type} {f : α → Nat} {xs : List α} {b : Nat}
    (h : ∀ a ∈ xs, f a = b) : times f xs = b ^ xs.length := by
  induction xs with
  | nil => simp [times]
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [times, List.length_cons, Nat.pow_succ, Nat.mul_comm _ b, h.1, ih h.2]

-- At most one moving factor. All other factors are constant across children.
theorem times_average {α : Type} (q : Nat) (active : α → Prop)
    (before : α → Nat) (after : Nat → α → Nat) (xs : List α)
    (sep : xs.Pairwise fun a b => active a → ¬active b)
    (ave : ∀ a ∈ xs, total (fun c => after c a) q = q * before a)
    (stay : ∀ a ∈ xs, ¬active a → ∀ c, after c a = before a) :
    total (fun c => times (after c) xs) q = q * times before xs := by
  induction xs with
  | nil => simp [times, total_const]
  | cons x xs ih =>
    rw [List.pairwise_cons] at sep
    simp only [List.forall_mem_cons] at stay ave
    by_cases h : active x
    · have ht (c : Nat) : times (after c) xs = times before xs :=
        times_congr fun y hy => stay.2 y hy (sep.1 y hy h) c
      have step (c : Nat) :
          times (after c) (x :: xs) = times before xs * after c x := by
        rw [times, ht, Nat.mul_comm]
      simp only [step, total_mul, ave.1]
      rw [times]
      ac_rfl
    · have hs (c : Nat) := stay.1 h c
      have ta := ih sep.2 ave.2 stay.2
      simp only [times, hs, total_mul, ta]
      ac_rfl

abbrev Lit := Nat × Nat
abbrev Word := List Lit
abbrev Request := List Word
abbrev Coloring := Nat → Nat

def touches (i : Nat) (w : Word) : Prop := ∃ x ∈ w, x.1 = i

def goodWord (q r n : Nat) (w : Word) : Prop :=
  w.length ≤ r ∧ (∀ x ∈ w, x.1 < n ∧ x.2 < q) ∧
  w.Pairwise (fun a b => a.1 ≠ b.1)

def good (q r n p : Nat) (d : Request) : Prop :=
  d.length = p ∧ (∀ w ∈ d, goodWord q r n w) ∧
  ∀ i, d.Pairwise fun a b => touches i a → ¬ touches i b

def extend (a : Coloring) (i c : Nat) : Coloring :=
  fun j => if j = i then c else a j

def digit (q i : Nat) (a : Coloring) (x : Lit) : Nat :=
  if x.1 < i then (if a x.1 = x.2 then q else 0) else 1

def gain (q r i : Nat) (a : Coloring) (w : Word) :=
  q^(r-w.length) * times (digit q i a) w

def miss (q r i : Nat) (a : Coloring) (w : Word) := q^r - gain q r i a w
def cost (q r i : Nat) (a : Coloring) (d : Request) := times (miss q r i a) d
def score (q r i : Nat) (a : Coloring) (ds : List Request) :=
  (ds.map (cost q r i a)).sum

theorem digit_fixed (q i c : Nat) (a : Coloring) {x : Lit} (h : x.1 ≠ i) :
    digit q (i+1) (extend a i c) x = digit q i a x := by
  simp [digit, extend, h, show (x.1 < i+1) = (x.1 < i) from propext (by omega)]

theorem digit_average (q i : Nat) (a : Coloring) {x : Lit} (h : x.2 < q) :
    total (fun c => digit q (i+1) (extend a i c) x) q = q * digit q i a x := by
  by_cases hx : x.1 = i
  · simp [digit, extend, hx, total_one, h]
  · simp only [digit_fixed q i _ a hx, total_const]

theorem gain_bound {q r n : Nat} (hq : 0 < q) (i : Nat) (a : Coloring)
    {w : Word} (hw : goodWord q r n w) : gain q r i a w ≤ q^r := by
  have h := hw.1
  have hl : ∀ x ∈ w, digit q i a x ≤ q := by
    intro x _
    unfold digit
    split
    · split <;> omega
    · omega
  unfold gain
  have e := Nat.mul_le_mul_left (q^(r-w.length)) (times_le hl)
  rwa [← Nat.pow_add, Nat.sub_add_cancel h] at e

theorem miss_average {q r n : Nat} (hq : 0 < q) (i : Nat) (a : Coloring)
    {w : Word} (hw : goodWord q r n w) :
    total (fun c => miss q r (i+1) (extend a i c) w) q = q * miss q r i a w := by
  have sep : w.Pairwise fun x y => x.1 = i → ¬ y.1 = i := by
    exact hw.2.2.imp (fun h e f => h (e.trans f.symm))
  have t := times_average q (fun x : Lit => x.1 = i) (digit q i a)
    (fun c => digit q (i+1) (extend a i c)) w sep
    (fun x hx => digit_average q i a (hw.2.1 x hx).2)
    (fun _ _ h c => digit_fixed q i c a h)
  have ga : total (fun c => gain q r (i+1) (extend a i c) w) q = q * gain q r i a w := by
    unfold gain
    rw [total_mul, t]
    ac_rfl
  have e := total_add q (fun c => miss q r (i+1) (extend a i c) w)
    (fun c => gain q r (i+1) (extend a i c) w)
  have sub (c : Nat) := Nat.sub_add_cancel (gain_bound hq (i+1) (extend a i c) hw)
  simp only [miss, sub, total_const, ga] at e
  unfold miss
  rw [Nat.mul_sub]
  omega

theorem cost_average {q r n p : Nat} (hq : 0 < q) (i : Nat) (a : Coloring)
    {d : Request} (hd : good q r n p d) :
    total (fun c => cost q r (i+1) (extend a i c) d) q = q * cost q r i a d := by
  apply times_average q (touches i) (miss q r i a)
    (fun c => miss q r (i+1) (extend a i c)) d (hd.2.2 i)
  · exact fun _ hw => miss_average hq i a (hd.2.1 _ hw)
  · intro w _ hn c
    have ht : times (digit q (i+1) (extend a i c)) w = times (digit q i a) w :=
      times_congr fun x hx => digit_fixed _ _ _ _ (fun e => hn ⟨x, hx, e⟩)
    simp only [miss, gain, ht]

theorem score_average {q r n p : Nat} (hq : 0 < q) (i : Nat) (a : Coloring)
    {ds : List Request} (hs : ∀ d ∈ ds, good q r n p d) :
    total (fun c => score q r (i+1) (extend a i c) ds) q = q * score q r i a ds := by
  induction ds with
  | nil => simp [score, total_const]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hs
    have a1 := cost_average hq i a hs.1
    have a2 := ih hs.2
    unfold score at a2 ⊢
    simp only [List.map_cons, List.sum_cons, total_add, a1, a2, Nat.left_distrib]

-- Search q entries in increasing order, retaining the first minimum.
def best (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if f j < f (best f j) then j else best f j

theorem best_lt (f : Nat → Nat) {q : Nat} (hq : 0 < q) : best f q < q := by
  induction q with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp [best]
    | succ j =>
      have h := ih (by omega)
      rw [best]
      split <;> omega

theorem best_le (f : Nat → Nat) {q c : Nat} (hc : c < q) :
    f (best f q) ≤ f c := by
  induction q with
  | zero => omega
  | succ j ih =>
    rw [best]
    by_cases h : c = j
    · subst c; split <;> omega
    · have hi := ih (by omega)
      split <;> omega

theorem best_score (f : Nat → Nat) {q v : Nat} (hq : 0 < q)
    (he : total f q = q * v) : f (best f q) ≤ v := by
  have lower (j : Nat) (hj : j ≤ q) : j * f (best f q) ≤ total f j := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      rw [Nat.succ_mul, total]
      exact Nat.add_le_add (ih (by omega)) (best_le f (by omega))
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (lower q (Nat.le_refl _)) (Nat.le_of_eq he)) hq

def run (q r : Nat) (ds : List Request) : Nat → Coloring
  | 0 => fun _ => 0
  | i+1 =>
    let a := run q r ds i
    let f := fun c => score q r (i+1) (extend a i c) ds
    extend a i (best f q)

theorem palette {q : Nat} (hq : 0 < q) (r : Nat) (ds : List Request) (n j : Nat) :
    run q r ds n j < q := by
  induction n with
  | zero => exact hq
  | succ i ih =>
    simp only [run, extend]
    split
    · exact best_lt _ hq
    · exact ih

theorem initial {q r n p : Nat} (hq : 0 < q) (a : Coloring)
    {ds : List Request} (hs : ∀ d ∈ ds, good q r n p d) :
    score q r 0 a ds ≤ ds.length * (q^r-1)^p := by
  induction ds with
  | nil => simp [score]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hs
    have hm (w : Word) (_ : w ∈ d) : miss q r 0 a w ≤ q^r - 1 := by
      have ht : times (digit q 0 a) w = 1^w.length :=
        times_const fun _ _ => by simp [digit]
      have hp : 0 < q^(r-w.length) := Nat.pow_pos hq
      simp only [miss, gain, ht, Nat.one_pow, Nat.mul_one]
      omega
    have hc : cost q r 0 a d ≤ (q^r-1)^p := by
      have he := times_le hm
      rwa [hs.1.1] at he
    have htail := ih hs.2
    unfold score at htail ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem running_bound {q r n p : Nat} (hq : 0 < q) (i : Nat)
    {ds : List Request} (hs : ∀ d ∈ ds, good q r n p d) :
    score q r i (run q r ds i) ds ≤ ds.length * (q^r-1)^p := by
  induction i with
  | zero => exact initial hq _ hs
  | succ i ih =>
    exact Nat.le_trans (best_score _ hq (score_average hq i (run q r ds i) hs)) ih

theorem cost_le_score (q r n : Nat) (a : Coloring) {d : Request}
    {ds : List Request} (h : d ∈ ds) : cost q r n a d ≤ score q r n a ds := by
  induction ds with
  | nil => simp at h
  | cons x xs ih =>
    unfold score
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with h | h
    · subst x; omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem times_zero {α : Type} (f : α → Nat) {x : α} {xs : List α}
    (h : x ∈ xs) (hz : f x = 0) : times f xs = 0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [times]
    rcases List.mem_cons.mp h with h | h
    · subst y; simp [hz]
    · simp [ih h]

def realizes (a : Coloring) (w : Word) : Prop := ∀ x ∈ w, a x.1 = x.2

theorem small_factor {α : Type} (f : α → Nat) {xs : List α} {b : Nat}
    (h : times f xs < b^xs.length) : ∃ x ∈ xs, f x < b := by
  induction xs with
  | nil => simp [times] at h
  | cons a xs ih =>
    by_cases h1 : f a < b
    · exact ⟨a, by simp, h1⟩
    · have ht : times f xs < b^xs.length := by
        rw [times, List.length_cons, Nat.pow_succ, Nat.mul_comm _ b] at h
        by_cases h2 : times f xs < b^xs.length
        · exact h2
        · exact False.elim ((Nat.not_le.mpr h) (Nat.mul_le_mul
            (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2)))
      obtain ⟨x, hx, hlt⟩ := ih ht
      exact ⟨x, List.mem_cons_of_mem _ hx, hlt⟩

theorem terminal {q r n p : Nat} {a : Coloring} {d : Request}
    (hd : good q r n p d) (he : cost q r n a d < (q^r)^p) :
    ∃ w ∈ d, realizes a w := by
  rw [← hd.1] at he
  obtain ⟨w, hw, low⟩ := small_factor (miss q r n a) he
  refine ⟨w, hw, ?_⟩
  intro x hx
  by_cases ht : a x.1 = x.2
  · exact ht
  · have z : digit q n a x = 0 := by
      simp [digit, (hd.2.1 w hw).2.1 x hx, ht]
    simp [miss, gain, times_zero _ hx z] at low

theorem greedy_coloring {q r n p : Nat} {ds : List Request} (hq : 0 < q)
    (hs : ∀ d ∈ ds, good q r n p d)
    (slack : ds.length * (q^r-1)^p < (q^r)^p) :
    (∀ j, run q r ds n j < q) ∧
    ∀ d ∈ ds, ∃ w ∈ d, realizes (run q r ds n) w := by
  refine ⟨palette hq _ _ _, ?_⟩
  intro d hd
  exact terminal (hs d hd) (Nat.lt_of_le_of_lt
    (Nat.le_trans (cost_le_score _ _ _ _ hd) (running_bound hq n hs)) slack)

-- One block of Q petals halves the upper bound on the failure weight.
theorem binomial_two (a t : Nat) :
    a^(t+1) + (t+1) * a^t ≤ (a+1)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e := Nat.mul_le_mul_right (a+1) ih
    rw [Nat.pow_succ (a+1) (t+1)]
    refine Nat.le_trans ?_ e
    rw [Nat.mul_add _ a 1, Nat.mul_one, Nat.add_mul _ _ a,
      Nat.pow_succ a (t+1), Nat.succ_mul (t+1), Nat.mul_assoc (t+1) (a^t),
      ← Nat.pow_succ a t, show a^t.succ = a^(t+1) from rfl]
    omega

theorem block (Q : Nat) (h : 1 ≤ Q) : 2*(Q-1)^Q ≤ Q^Q := by
  cases Q with
  | zero => omega
  | succ a =>
    have e := binomial_two a a
    have g : a^(a+1) ≤ (a+1)*a^a := by
      rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_comm a]
      omega
    rw [Nat.succ_sub_one]
    omega

theorem sufficient {Q m u : Nat} (hq : 2 ≤ Q) (hm : m < 2^u) :
    m*(Q-1)^(Q*u) < Q^(Q*u) := by
  have h := Nat.pow_le_pow_left (block Q (by omega)) u
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  have hpos : 0 < (Q-1)^(Q*u) := Nat.pow_pos (by omega)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm hpos) h

theorem covered {q r n u : Nat} {ds : List Request}
    (hq : 0 < q) (hQ : 2 ≤ q^r)
    (hs : ∀ d ∈ ds, good q r n (q^r*u) d)
    (small : ds.length < 2^u) :
    (∀ j, run q r ds n j < q) ∧
    ∀ d ∈ ds, ∃ w ∈ d, realizes (run q r ds n) w :=
  greedy_coloring hq hs (sufficient hQ small)


-- From an actual list of clean petals to requests, including repeated vertices
-- across different flowers. The choice of the fixed output term precedes this.
abbrev Vertices := List Nat

structure Flower where
  core : Vertices
  h : Nat
  petals : List Vertices

def legal (q n p : Nat) (fixed : Vertices) (f : Flower) : Prop :=
  f.core.length + f.h ≤ q ∧ f.petals.length = p ∧
  (∀ s ∈ f.petals, s.length = f.h ∧ s.Nodup ∧ ∀ x ∈ s, x < n ∧ x ∉ fixed) ∧
  f.petals.Pairwise (fun s t => ∀ x ∈ s, x ∉ t)

def patterns (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | h+1 => (List.range q).flatMap (fun c => (patterns q h).map (c :: ·))

theorem flat_length {α β : Type} {xs : List α} {f : α → List β} {k : Nat}
    (h : ∀ x ∈ xs, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih h.2) h.1

theorem patterns_length (q h : Nat) : (patterns q h).length ≤ q^h := by
  induction h with
  | zero => simp [patterns]
  | succ h ih =>
    rw [patterns, Nat.pow_succ, Nat.mul_comm]
    have b := flat_length (xs := List.range q)
      (f := fun c => (patterns q h).map (c :: ·)) (k := q^h)
      (fun _ _ => by simpa using ih)
    rwa [List.length_range] at b

theorem patterns_mem {q h : Nat} {w : List Nat} :
    w ∈ patterns q h ↔ w.length = h ∧ ∀ c ∈ w, c < q := by
  induction h generalizing w with
  | zero => simp [patterns]; intro e; simp [e]
  | succ h ih =>
    cases w with
    | nil => simp [patterns]
    | cons c w =>
      simp only [patterns, List.mem_flatMap, List.mem_range, List.mem_map,
        List.cons.injEq, List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨x, hx, y, hy, rfl, rfl⟩
        exact ⟨(ih.mp hy).1, hx, (ih.mp hy).2⟩
      · rintro ⟨len, hc, hw⟩
        exact ⟨c, hc, w, ih.mpr ⟨len, hw⟩, rfl, rfl⟩

def request (f : Flower) (w : List Nat) : Request :=
  f.petals.map (fun s => s.zip w)

def compile (q : Nat) (fs : List Flower) : List Request :=
  fs.flatMap fun f => (patterns q f.h).map (request f)

theorem compile_length {q n p : Nat} {fixed : Vertices} {fs : List Flower}
    (hq : 0 < q) (ok : ∀ f ∈ fs, legal q n p fixed f) :
    (compile q fs).length ≤ fs.length * q^q := by
  apply flat_length
  intro f hf
  have hl := (ok f hf).1
  rw [List.length_map]
  exact Nat.le_trans (patterns_length q f.h) (Nat.pow_le_pow_right hq (by omega))

theorem compile_good {q n p : Nat} {fixed : Vertices} {fs : List Flower}
    (ok : ∀ f ∈ fs, legal q n p fixed f) :
    ∀ d ∈ compile q fs, good q q n p d := by
  intro d hd
  obtain ⟨f, hf, ht⟩ := List.mem_flatMap.mp hd
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  obtain ⟨wl, wc⟩ := patterns_mem.mp hw
  obtain ⟨bound, cnt, rows, sep⟩ := ok f hf
  have proj (s : Vertices) (hs : s ∈ f.petals) :
      (s.zip w).map Prod.fst = s := List.map_fst_zip (by rw [(rows s hs).1, wl]; exact Nat.le_refl _)
  refine ⟨by simp [request, cnt], ?_, ?_⟩
  · intro v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
    obtain ⟨len, nd, vars⟩ := rows s hs
    refine ⟨by rw [List.length_zip, len, wl]; omega, ?_, ?_⟩
    · intro x hx
      have hx1 : x.1 ∈ s := by
        rw [← proj s hs]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      have hx2 : x.2 ∈ w := by
        rw [← List.map_snd_zip (l₁ := s) (l₂ := w) (by omega)]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      exact ⟨(vars _ hx1).1, wc _ hx2⟩
    · have nd' : ((s.zip w).map Prod.fst).Nodup := by rw [proj s hs]; exact nd
      exact List.pairwise_map.mp nd'
  · intro i
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ sep
    intro s t hs ht dis u v
    obtain ⟨x, hx, ex⟩ := u
    obtain ⟨y, hy, ey⟩ := v
    have mi : i ∈ s := by rw [← proj s hs]; exact List.mem_map.mpr ⟨x,hx,ex⟩
    have mj : i ∈ t := by rw [← proj t ht]; exact List.mem_map.mpr ⟨y,hy,ey⟩
    exact dis i mi mj

theorem subset_length {xs ys : List Nat} (d : xs.Nodup) (sub : ∀ i ∈ xs, i ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at d
    simp only [List.forall_mem_cons] at sub
    have aux : xs.length ≤ (ys.erase a).length := by
      apply ih d.2
      intro x hx
      apply (List.mem_erase_of_ne (by intro e; subst x; exact d.1 hx)).mpr
      exact sub.2 _ hx
    rw [List.length_erase_of_mem sub.1] at aux
    have notnil : ys ≠ [] := by intro e; have hh := sub.1; simp [e] at hh
    have pos := List.length_pos_iff.mpr notnil
    rw [List.length_cons]
    omega

theorem extend_palette {q h : Nat} {u : List Nat} (d : u.Nodup)
    (bound : u.length + h ≤ q) : ∃ w ∈ patterns q h, (u ++ w).Nodup := by
  induction h generalizing u with
  | zero => exact ⟨[], by simp [patterns], by simpa⟩
  | succ h ih =>
    have free : ∃ c ∈ List.range q, c ∉ u := by
      apply Classical.byContradiction
      intro no
      have sub (c : Nat) (hc : c ∈ List.range q) : c ∈ u := by
        by_cases e : c ∈ u
        · exact e
        · exact False.elim (no ⟨c,hc,e⟩)
      have le := subset_length List.nodup_range sub
      rw [List.length_range] at le
      omega
    obtain ⟨c, hc, absent⟩ := free
    have nu : (u ++ [c]).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨d, by simp, ?_⟩
      intro x hx y hy e
      simp only [List.mem_singleton] at hy
      exact absent (hy ▸ e ▸ hx)
    obtain ⟨w, hw, ext⟩ := ih nu (by rw [List.length_append]; simp; omega)
    refine ⟨c :: w, ?_, by simpa using ext⟩
    exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨w,hw,rfl⟩⟩

def override (fixed : Vertices) (preset a : Coloring) : Coloring :=
  fun i => if i ∈ fixed then preset i else a i

def rainbow (a : Coloring) (s : Vertices) : Prop := (s.map a).Nodup

def paint (q n : Nat) (fs : List Flower) (fixed : Vertices) (preset : Coloring) :=
  override fixed preset (run q q (compile q fs) n)

-- A single assignment works at once for all compressions. Only the petals
-- need to avoid the precolored output. Cores may overlap that output.
theorem simultaneous {q n u : Nat} (fs : List Flower) (fixed : Vertices) (preset : Coloring)
    (hq : 0 < q) (hQ : 2 ≤ q^q)
    (valid : ∀ i ∈ fixed, preset i < q) (out : rainbow preset fixed)
    (ok : ∀ f ∈ fs, legal q n (q^q*u) fixed f)
    (small : fs.length * q^q < 2^u) :
    let a := paint q n fs fixed preset
    (∀ i, a i < q) ∧ rainbow a fixed ∧
    ∀ f ∈ fs, rainbow a f.core → ∃ s ∈ f.petals, rainbow a (f.core ++ s) := by
  obtain ⟨colors,real⟩ := covered hq hQ (compile_good ok)
    (Nat.lt_of_le_of_lt (compile_length hq ok) small)
  let a := paint q n fs fixed preset
  have pin (i : Nat) (hi : i ∈ fixed) : a i = preset i := by
    simp [a, paint, override, hi]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change a i < q
    by_cases hi : i ∈ fixed
    · rw [pin i hi]; exact valid i hi
    · simpa [a, paint, override, hi] using colors i
  · change (fixed.map a).Nodup
    rw [List.map_congr_left pin]
    exact out
  · intro f hf core
    obtain ⟨bound,_,rows,_⟩ := ok f hf
    change (f.core.map a).Nodup at core
    obtain ⟨w, hw, distinct⟩ := extend_palette core (h := f.h) (q := q)
      (by rw [List.length_map]; exact bound)
    have listed : request f w ∈ compile q fs :=
      List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨w,hw,rfl⟩⟩
    obtain ⟨v,hv,hit⟩ := real _ listed
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    have len : s.length = w.length := (rows s hs).1.trans (patterns_mem.mp hw).1.symm
    have pr : (s.zip w).map Prod.fst = s := List.map_fst_zip (Nat.le_of_eq len)
    have eq : s.map a = w := by
      calc
        s.map a = ((s.zip w).map Prod.fst).map a := by rw [pr]
        _ = (s.zip w).map Prod.snd := by
          rw [List.map_map]
          apply List.map_congr_left
          intro x hx
          have mem : x.1 ∈ s := by rw [← pr]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
          have clean := ((rows s hs).2.2 x.1 mem).2
          simpa [Function.comp, a, paint, override, clean] using hit x hx
        _ = w := List.map_snd_zip (Nat.le_of_eq len.symm)
    refine ⟨s,hs,?_⟩
    change ((f.core ++ s).map a).Nodup
    rw [List.map_append, eq]
    exact distinct


/-- Store previous colors, so computing a score never reruns the search for a color. -/
def readColors (xs : List Nat) : Coloring := fun v => xs[v]?.getD 0

theorem read_snoc (xs : List Nat) (x : Nat) :
    readColors (xs ++ [x]) = extend (readColors xs) xs.length x := by
  funext v
  unfold readColors extend
  by_cases h : v < xs.length
  · rw [List.getElem?_append_left h,ite_eq_right (by omega)]
  by_cases he : v = xs.length
  · subst v
    simp
  · rw [List.getElem?_eq_none (by simp; omega),ite_eq_right he]
    simp [List.getElem?_eq_none (show xs.length ≤ v by omega)]

def colors (q r : Nat) (ds : List Request) : Nat → List Nat
  | 0 => []
  | i+1 =>
    let xs := colors q r ds i
    let costAt := fun c => score q r (i+1) (extend (readColors xs) i c) ds
    xs ++ [best costAt q]

theorem colors_spec (q r : Nat) (ds : List Request) (n : Nat) :
    (colors q r ds n).length = n ∧ readColors (colors q r ds n) = run q r ds n := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    funext v
    simp [readColors,colors,run]
  | succ i ih =>
    rw [colors]
    simp only [List.length_append,List.length_cons,List.length_nil,read_snoc,ih.1,ih.2]
    exact ⟨trivial,rfl⟩

def paintTable (q n : Nat) (fs : List Flower) (fixed : Vertices) (preset : Coloring) :=
  let xs := colors q q (compile q fs) n
  override fixed preset (readColors xs)

theorem paintTable_eq (q n : Nat) (fs : List Flower) (fixed : Vertices) (preset : Coloring) :
    paintTable q n fs fixed preset = paint q n fs fixed preset := by
  simp only [paintTable,paint,(colors_spec _ _ _ _).2]

end CliqueColoring
