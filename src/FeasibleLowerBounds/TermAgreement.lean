module
public import FeasibleLowerBounds.TermPaired

/-! Agreement of comprehension, bounded recursion, and the four mutually defined syntactic classes. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime.Agreement
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal FeasibleLowerBounds.Internal.Word FeasibleLowerBounds.Internal.Word.Bootstrap
open FeasibleLowerBounds.Internal.Restriction
open BinaryWord (unary usize)
noncomputable section
variable {Γ Δ : List Sort2}
local notation "E" => B.toLFPInterp

variable {η : Context B Γ} {ρ : Data Γ}

theorem lt_index {i : B.Num} {m : ℕ} (h : idx i = m) (k : ℕ) :
    B.lt (atN k) i ↔ Std.lt k m := by
  erw [lt,index,h,std_lt]

theorem ext {x : B.Str} {y : Std.Str} (h : ∀ k : ℕ, B.bit x (atN k) ↔ Std.bit y k) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  exact Bool.eq_iff_iff.mpr ((entry x k).symm.trans (h k))

theorem comp (h : Paired η ρ) (t : L2NumTerm Γ) (p : OpenFormula (.num :: Γ)) (hp : FRel p) :
    B.compStrVal t p η = Std.compStrVal t p ρ := by
  apply ext
  intro k
  exact (B.compStr_bit t p η _).trans ((and_congr (lt_index (bound h t) k)
    (hp (h.num (index k)))).trans (Std.compStr_bit t p ρ _).symm)

theorem recurs (g : LFPStrTerm Γ) (u : LFPStrTerm (.num :: .str :: Γ))
    (t : L2NumTerm (.num :: Γ)) (h : Paired η ρ) {i : B.Num} {m : ℕ}
    (hi : idx i = m) (hg : SRel g) (hu : SRel u) :
    B.limRecVal g u t i η = Std.limRecVal g u t m ρ := by
  suffices e : ∀ n : ℕ, B.limRecVal g u t (atN n) η = Std.limRecVal g u t n ρ by
    rw [show i = atN m from injective (hi.trans (index m).symm)]
    exact e m
  intro n
  induction n with
  | zero =>
    exact (B.limRec_zero g u t η).trans ((hg h).trans (Std.limRec_zero g u t ρ).symm)
  | succ n ih =>
    apply ext
    intro k
    apply (B.limRec_succ g u t (atN n) η (atN k)).trans
    refine Iff.trans (and_congr (lt_index (bound (h.num (index n)) t) k) ?_)
      (Std.limRec_succ g u t n ρ k).symm
    have he := hu ((h.str ih).num (index n))
    erw [he]
    exact entry _ k

theorem num_eq {i j : B.Num} {m n : ℕ} (hi : idx i = m) (hj : idx j = n) :
    i = j ↔ m = n := by rw [← hi,← hj,injective.eq_iff]

theorem le_eq {i j : B.Num} {m n : ℕ} (hi : idx i = m) (hj : idx j = n) :
    B.le i j ↔ Std.le m n := by rw [le,hi,hj]; rfl

theorem bit_eq {x : B.Str} {y : ℕ} {i : B.Num} {m : ℕ} (hx : x = y) (hi : idx i = m) :
    B.bit x i ↔ Std.bit y m := by erw [hx,bit,hi]; rfl

theorem diffs {x y : B.Str} {j k : ℕ} (hx : x = j) (hy : y = k) :
    idx (B.fSE x y) = Std.fSE j k := by erw [hx,hy]; exact diff_index _ _

local macro "agree% " r:ident : term => `(
  $r (motive_1 := fun _ => NRel) (motive_2 := fun _ => SRel)
    (motive_3 := fun _ => FRel) (motive_4 := fun _ _ => TRel)
    (fun i => by intro _ _ h; exact h.nums i)
    (by intro _ _ _ _; exact zero)
    (by intro _ _ _ _; exact one)
    (fun _ _ a b => by intro _ _ h; exact (add ..).trans (congrArg₂ Nat.add (a h) (b h)))
    (fun _ _ a b => by intro _ _ h; exact (mul ..).trans (congrArg₂ Nat.mul (a h) (b h)))
    (fun _ a => by intro _ _ h; exact (pred _).trans (congrArg (fun i : ℕ => i-1) (a h)))
    (fun _ a => by intro _ _ h; exact (len _).trans (congrArg Nat.size (a h)))
    (fun _ _ a b => by intro _ _ h; exact diffs (a h) (b h))
    (fun t p _ hp hσ => by intro _ _ h; exact first (hσ h) t p hp)
    (fun i => by intro _ _ h; exact h.strs i)
    (fun t p _ hp hσ => by intro _ _ h; exact comp (hσ h) t p hp)
    (fun g u t _ _ hg hu hn hσ => by intro _ _ h; exact recurs g u t (hσ h) (hn h) hg hu)
    (fun _ _ a b => by intro _ _ h; exact num_eq (a h) (b h))
    (fun _ _ a b => by intro _ _ h; exact iff_of_eq (congrArg₂ Eq (a h) (b h)))
    (fun _ _ a b => by intro _ _ h; exact le_eq (a h) (b h))
    (fun _ _ a b => by intro _ _ h; exact bit_eq (a h) (b h))
    (fun _ a => by intro _ _ h; exact not_congr (a h))
    (fun _ _ a b => by intro _ _ h; exact and_congr (a h) (b h))
    (fun _ _ a b => by intro _ _ h; exact or_congr (a h) (b h))
    (fun _ _ a b => by intro _ _ h; exact imp_congr (a h) (b h))
    (by intro _ _ _ _; constructor <;> intro i <;> cases i)
    (fun _ _ a b => by intro _ _ h; exact (b h).num (a h))
    (fun _ _ a b => by intro _ _ h; exact (b h).str (a h)))

theorem number (t : LFPNumTerm Γ) : NRel t := (agree% LFPNumTerm.rec) t
theorem string (t : LFPStrTerm Γ) : SRel t := (agree% LFPStrTerm.rec) t
theorem formula (p : OpenFormula Γ) : FRel p := (agree% OpenFormula.rec) p
theorem tuple (ts : TermEnv Γ Δ) : TRel ts := (agree% TermEnv.rec) ts

end
end FeasibleLowerBounds.TermTime.Agreement
