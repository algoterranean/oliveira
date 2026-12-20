module
public import FeasibleLowerBounds.ParityPolynomial

/-! Uniform resource inequalities for the parity restriction at every internal length above a standard threshold. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

def count (n s : M.Num) (r : ℕ) :=
  M.add (M.mul s (M.mul (M.add (M.add n (num M 2)) s) (num M (2^r)))) s

def width (n : M.Num) (r ℓ : ℕ) := (supportPoly r ℓ).val M (Binary.digits M n)

def limit (n : M.Num) (ℓ : ℕ) :=
  pow M (Product.power M (Binary.cap M n) (Binary.two M) (Binary.digits M n)) (exponent ℓ+1)

def Space (n s b : M.Num) (d ℓ q : ℕ) :=
  let r := rank d ℓ
  M.le (num M (r+q)) b ∧
    M.lt (M.mul (count M n s r) (pow M (width M n r ℓ) (r+1))) (pow M b (r+1)) ∧
    M.lt (count M n s r) (limit M n ℓ)

variable {n s : M.Num} {d ℓ r q : ℕ}

theorem count_le (hn : M.le M.one n) (hs : M.le s (pow M n ℓ))
    (hc : M.le (num M (volumePoly r ℓ).coeff) n) :
    M.le (count M n s r) (pow M n (exponent ℓ)) := by
  have h : M.le (count M n s r) ((volumePoly r ℓ).val M n) :=
    addMono M (mulMonoBoth M hs (mulMonoR M (addMono M (reflN M _) hs) _)) hs
  apply M.le_trans (M.le_trans h (Poly.bound M hn _))
  apply M.le_trans (mulMonoR M hc _)
  rw [mulComm]
  exact pow_mono M hn (volume_deg r ℓ)

def charge (d ℓ : ℕ) : Poly :=
  let r := rank d ℓ
  .mul (.c ((2^(2^d))^(exponent ℓ+2))) (.power (supportPoly r ℓ) (r+1))

theorem enough (hn : M.le M.one n)
    (hc : M.le (count M n s (rank d ℓ)) (pow M n (exponent ℓ)))
    (hb : M.le (num M (rank d ℓ+q)) (iter M n d))
    (he : M.lt ((charge d ℓ).val M (Binary.digits M n)) n) :
    Space M n s (iter M n d) d ℓ q := by
  let K := exponent ℓ
  let r := rank d ℓ
  let b := iter M n d
  let a := num M ((2^(2^d))^(K+2))
  let w := pow M (width M n r ℓ) (r+1)
  let v := count M n s r
  have hr : 0 < r := (cut_spec d ℓ).1
  have hp : M.le M.one b := M.le_trans (numPos M (show 1 ≤ r+q from by omega)) hb
  change M.lt (M.mul a w) n at he
  refine ⟨hb,?_,?_⟩
  · apply stripMul M (a := a)
    have h₀ := leLt M (mulMonoR M hc (M.mul a w)) (mulStrictL M (powPos M hn K) he)
    have h₁ := pow_mono M hn (by omega : K+1 ≤ K+2)
    have h₂ := powMono M (iter_upper M hp) (K+2)
    rw [powMul,← numPower,powPow] at h₂
    rw [show M.mul a (M.mul v w) = M.mul v (M.mul a w) from by ac_rfl]
    rw [(cut_spec d ℓ).2]
    exact ltLe M h₀ (M.le_trans h₁ h₂)
  · exact leLt M (M.le_trans hc (pow_mono M hn (Nat.le_succ _)))
      (powStrict M (Binary.above M n hn) (Nat.succ_pos _))

theorem uniform (d ℓ q : ℕ) :
    ∃ N : ℕ, ∀ (M : VPVModel.{u}) (n s : M.Num),
      M.le (num M N) n → M.le s (pow M n ℓ) →
      Space M n s (iter M n d) d ℓ q := by
  obtain ⟨N,hN⟩ := Poly.small.{u} (charge d ℓ)
  let r := rank d ℓ
  let C := (volumePoly r ℓ).coeff
  let D := (r+q)^(2^d)
  let H := max (max 1 C) (max N D)
  refine ⟨H,fun M n s hn hs => ?_⟩
  have below (j : ℕ) (hj : j ≤ H) := M.le_trans ((Small.le_iff M).mpr hj) hn
  have hpos := M.le_trans (numPos M (a := 1) le_rfl) (below 1 (by unfold H; omega))
  have h := below D (by unfold H; omega)
  unfold D at h
  rw [numPower] at h
  exact enough M hpos (count_le M hpos hs (below C (by unfold H; omega)))
    ((le_iter M _ _ _).mpr h) (hN M _ (below N (by unfold H; omega)))

theorem earlier (h : Space M n s (iter M n d) d ℓ q) {j : ℕ} (hj : j ≤ d) :
    Space M n s (iter M n j) d ℓ q :=
  ⟨M.le_trans h.1 (anti M n hj),ltLe M h.2.1 (powMono M (anti M n hj) _),h.2.2⟩

def capTerm (X : LFPNumTerm Γ) :=
  let d := LFPNumTerm.add (Γ := Γ) .one .one
  Product.powerTerm (.mul X d) d (Binary.term X)

theorem cap_eval (X : LFPNumTerm Γ) (ρ : Context M Γ) :
    (capTerm X).eval M.toLFPInterp ρ =
      let n := X.eval M.toLFPInterp ρ
      Product.power M (Binary.cap M n) (Binary.two M) (Binary.digits M n) := by
  rfl

def countTerm (X Y : LFPNumTerm Γ) (r : ℕ) :=
  LFPNumTerm.add (.mul Y (.mul (.add (.add X (literal 2)) Y) (literal (2^r)))) Y

def spaceTest (X Y : LFPNumTerm Γ) (d ℓ q j : ℕ) : OpenFormula Γ :=
  let r := rank d ℓ
  let b := iterTerm X j
  let c := countTerm X Y r
  let w := (supportPoly r ℓ).term (Binary.term X)
  .and (.leNum (literal (r+q)) b)
    (.and (.leNum (.add (.mul c (powTerm w (r+1))) .one) (powTerm b (r+1)))
      (.leNum (.add c .one) (powTerm (capTerm X) (exponent ℓ+1))))

theorem space_iff (X Y : LFPNumTerm Γ) (d ℓ q j : ℕ) (ρ : Context M Γ) :
    (spaceTest X Y d ℓ q j).Realize M.toLFPInterp ρ ↔
      let n := X.eval M.toLFPInterp ρ
      Space M n (Y.eval M.toLFPInterp ρ) (iter M n j) d ℓ q := by
  simp only [spaceTest,OpenFormula.Realize,LFPNumTerm.eval,Space,countTerm,count,width,limit,
    literal_spec,powTerm_spec,cap_eval,Poly.term_eval,Binary.term_spec,iter_eval,succ_le]

end FeasibleLowerBounds.Internal.Restriction
