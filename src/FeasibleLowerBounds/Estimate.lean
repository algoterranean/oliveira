module
public import FeasibleLowerBounds.Budget

/-! Arithmetic estimates for the block width, register capacity, positive loss and number of requests. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


open Small Descent
variable (M : VPVModel.{u})
namespace Estimate

def block (w : M.Num) (k : ℕ) := Digit.div M (M.add w M.one) (num M k) w
def capacity (A : M.Num) (q : ℕ) := M.mul (num M (q+1)) (pow M A q)
def loss (A : M.Num) (q : ℕ) := M.mul (num M ((q+1)^2*2^q)) (pow M A (q+1))
def scale (q : ℕ) := q*(2*(q+1)*q^q + q)
def constant (q : ℕ) := (2*(q+1))^(q+1) * (q+1)^2 * 2^q * scale q^(q+1)
def threshold (q : ℕ) := max (2*(q+1)) (q^q)

theorem block_spec {w : M.Num} {k : ℕ} (hk : 1 ≤ k) (hw : M.le (num M k) w) :
    let b := block M w k
    M.le (M.mul (num M k) b) w ∧ M.le b w ∧ M.le w (M.mul (num M (2*k)) b) := by
  let b := block M w k
  let K := num M k
  have h : M.lt w (M.mul (M.add w M.one) K) := by
    have he := mulMonoL M (M.add w M.one) (numPos M hk)
    rw [mulOne] at he
    exact ltLe M (succN M _) he
  obtain ⟨hb,hr,he⟩ := Digit.split M _ _ _ h
  let d := Digit.rem M (M.add w M.one) K w
  change M.add (M.mul b K) d = w at he
  rw [mulComm] at he
  have h₁ : M.le (M.mul K b) w := by rw [← he]; exact M.b8 _ _
  have hp : M.le M.one b := by
    apply one_le
    intro hz
    rw [hz,M.b5,zeroAdd] at he
    exact (ltLe M hr hw).2 he
  have hd : M.le K (M.mul K b) := by
    rw [mulComm]; exact mulLower M hp _
  refine ⟨h₁,(M.b11 _ _).mpr hb,?_⟩
  change M.le w (M.mul (num M (2*k)) b)
  rw [Small.mul,mulAssoc,← Binary.two_eq,mulComm M (Binary.two M),Binary.twice]
  change M.le w (M.add (M.mul K b) (M.mul K b))
  rw [← he]
  exact addMono M (reflN M _) (M.le_trans hr.1 hd)

theorem palette_size {q : ℕ} (hq : 2 ≤ q) : 2 ≤ q^q := by
  have h : q^1 ≤ q^q := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_one] at h
  omega

theorem params {q : ℕ} (hq : 2 ≤ q) (p : M.Num) :
    let r := num M q
    let P := M.add p r
    Bank.Params M (capacity M (M.mul r P) q) r P q := by
  let r := num M q
  let P := M.add p r
  have hr : M.le (M.add M.one M.one) r := by
    rw [show M.add M.one M.one = num M 2 from Binary.two_eq M]
    exact (Small.le_iff M).mpr hq
  have h₁ := M.le_trans (M.b8 _ _) hr
  have hp : M.lt M.one P := by
    unfold P
    rw [addComm]
    exact (succ_le M).mp (M.le_trans hr (M.b8 _ _))
  have ha := mulPos M h₁ hp.1
  refine ⟨rfl,hr,hp,ha,reflN M _,?_⟩
  apply (succ_le M).mp
  apply M.le_trans hr
  apply M.le_trans (show M.le r (num M (q+1)) from M.b8 _ _)
  rw [capacity,mulComm]
  exact mulLower M (powPos M ha _) _

theorem charge_le (r P : M.Num) (q : ℕ) :
    M.le (Batch.charge M r P q) (loss M (M.mul r P) q) := by
  apply mulMonoR
  apply (Small.le_iff M).mpr
  apply Nat.mul_le_mul_right
  exact (Nat.pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))


theorem slot_factor (s A : M.Num) {q : ℕ} (hq : 2 ≤ q) :
    M.mul (M.mul s (M.mul (capacity M A q) (capacity M A q))) (num M (q^q)) =
      M.mul (M.mul (num M (q^q)) (M.mul s (M.mul (num M ((q+1)^2)) (pow M A (q+1)))))
        (pow M A (q-1)) := by
  rw [capacity,Nat.pow_two,Small.mul M (q+1)]
  calc
    _ = M.mul (M.mul (num M (q^q)) (M.mul s (M.mul (num M (q+1)) (num M (q+1)))))
         (M.mul (pow M A q) (pow M A q)) := by ac_rfl
    _ = _ := by
      rw [← pow_add,show q+q = q+1+(q-1) by omega,pow_add M A (q+1) (q-1)]
      ac_rfl

theorem slots {s A w b : M.Num} {q : ℕ} (hq : 2 ≤ q) (hw : M.le M.one w)
    (hQ : M.le (num M (q^q)) w) (hb : M.le b w)
    (hs : M.lt (M.mul s (loss M A q)) (pow M b (q+1))) :
    M.le (Menu.slots M (num M q) (M.mul s (M.mul (capacity M A q) (capacity M A q))) q)
      (pow M w (2*(q+1))) := by
  rw [Menu.slots,← numPower]
  by_cases hz : s = M.zero
  · rw [hz,zeroMul,zeroMul]; exact M.b9 _
  have hu : M.le (num M ((q+1)^2)) (num M ((q+1)^2*2^q)) := by
    apply (Small.le_iff M).mpr
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hl := M.le_trans (mulMonoL M s (mulMonoR M hu (pow M A (q+1)))) hs.1
  have hm := M.le_trans hl (powMono M hb (q+1))
  have ha : M.le A w := by
    by_contra hn
    have ht := powStrict M (Descent.notLe M hn) (Nat.succ_pos q)
    have hc := mulLower M (numPos M (show 1 ≤ (q+1)^2 from Nat.pow_pos (by omega))) (pow M A (q+1))
    exact (ltLe M ht (M.le_trans (M.le_trans hc (mulLower M (one_le M hz) _)) hm)).2 rfl
  rw [slot_factor M s A hq]
  apply M.le_trans (mulMonoBoth M (mulMonoBoth M hQ hm) (powMono M ha (q-1)))
  have he : M.mul (M.mul w (pow M w (q+1))) (pow M w (q-1)) =
      pow M w (1+(q+1)+(q-1)) := by
    rw [pow_add M w (1+(q+1)),pow_add M w 1,powOne]
  rw [he]
  exact pow_mono M hw (by omega)

theorem width_le {w : M.Num} (hw : M.le M.one w) (q : ℕ) :
    M.le (M.mul (num M q) (M.add (Binary.count M w (q^q) (2*(q+1))) (num M q)))
      (M.mul (num M (scale q)) (Binary.digits M w)) := by
  have h₀ := mulMonoL M (num M q) (Binary.positive M w hw)
  rw [mulOne] at h₀
  rw [scale,Small.mul,Small.add,mulAssoc,mulComm M (M.add _ _),mulAdd M (Binary.digits M w),Binary.count,
    Nat.mul_comm (q^q) (2*(q+1))]
  apply mulMonoL
  rw [mulComm M (Binary.digits M w) (num M q)]
  exact addMono M (reflN M _) h₀


def small (w s : M.Num) (q : ℕ) :=
  M.lt (M.mul (M.mul (num M (constant q)) s) (pow M (Binary.digits M w) (q+1))) (pow M w (q+1))

theorem loss_small {s A w b : M.Num} {q : ℕ}
    (hb : M.le w (M.mul (num M (2*(q+1))) b))
    (ha : M.le A (M.mul (num M (scale q)) (Binary.digits M w)))
    (hs : small M w s q) :
    M.lt (M.mul s (loss M A q)) (pow M b (q+1)) := by
  apply stripMul M (a := pow M (num M (2*(q+1))) (q+1))
  rw [← powMul]
  apply ltLe M _ (powMono M hb _)
  rw [loss]
  apply leLt M (mulMonoL M _ (mulMonoL M _ (mulMonoL M _ (powMono M ha _))))
  rw [powMul]
  unfold small constant at hs
  rw [Small.mul,Small.mul,Small.mul,numPower M (2*(q+1)),numPower M (scale q)] at hs
  rw [Small.mul M ((q+1)^2) (2^q)]
  refine Eq.mp (congrArg (fun x => M.lt x (pow M w (q+1))) ?_) hs
  ac_rfl


def length (w : M.Num) (q : ℕ) := Binary.count M w (q^q) (2*(q+1))
def width (w : M.Num) (q : ℕ) := M.mul (num M q) (M.add (length M w q) (num M q))
def registers (w : M.Num) (q : ℕ) := capacity M (width M w q) q
def ceiling (w : M.Num) (q : ℕ) := Binary.space M w (q^q) (2*(q+1))

theorem derive {s w : M.Num} {q : ℕ} (hq : 2 ≤ q)
    (hw : M.le (num M (threshold q)) w) (hs : small M w s q) :
    Bounds M w s (registers M w q) (num M q) (length M w q) (block M w (q+1)) (ceiling M w q) q := by
  have hk : M.le (num M (q+1)) w :=
    M.le_trans ((Small.le_iff M).mpr (Nat.le_trans (by omega : q+1 ≤ 2*(q+1)) (Nat.le_max_left _ _))) hw
  have hQ : M.le (num M (q^q)) w := M.le_trans ((Small.le_iff M).mpr (Nat.le_max_right _ _)) hw
  have hp := M.le_trans (numPos M (Nat.succ_pos q)) hk
  obtain ⟨hspan,hb,hl⟩ := block_spec M (Nat.succ_pos q) hk
  have hm := loss_small M hl (width_le M hp q) hs
  have ht := slots M hq hp hQ hb hm
  have ha := palette_size hq
  refine ⟨params M hq _,hspan,leLt M (mulMonoL M _ (charge_le M _ _ _)) hm,?_,?_⟩
  · rw [← numPower]
    exact Binary.exact_products M w _ (by omega) hp
  unfold ColorScan.budget
  rw [← numPower]
  exact Binary.strict M w _ ha hp (by omega) ht

end Estimate

end Internal
end FeasibleLowerBounds
