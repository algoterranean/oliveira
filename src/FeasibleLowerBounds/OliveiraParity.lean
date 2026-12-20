module
public import FeasibleLowerBounds.OliveiraSentence

/-! Problem 4.3. The verifier computes only the value of the input circuit and the target on an arbitrary assignment. Its formula has no refutation program or free trace. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace AC
open FeasibleLowerBounds.TermTime.Raw (premise)
abbrev Seven := Sort2.str :: Ordered.Six
def input (i : ScopedVar Ordered.Six .str) : LFPStrTerm Seven := .svar (.there i)
def x : LFPStrTerm Seven := .svar .here
def C : Ordered Seven :=
  ⟨.len (input .here),.len (input (.there .here)),input (.there (.there .here)),
    input (.there (.there (.there .here))),input (.there (.there (.there (.there .here))))⟩
def output : LFPNumTerm Seven := .len (input (.there (.there (.there (.there (.there .here))))))

def mismatch (d a : ℕ) (invert : Bool) : OpenFormula Seven :=
  let t := (C.network.task output 0 0).target a invert x
  .and (.leNum (.len x) C.width) (.not (Flip.eqv (.bit (C.trace d x) output) t))

def sentence (d ℓ a : ℕ) (invert : Bool) (N : ℕ) :=
  lower (premise d ℓ N) (mismatch d a invert)

variable (M : VPVModel.{0}) (η : Context M Ordered.Six)
local notation "D" => Ordered.matrix
local notation "E" => M.toLFPInterp
local notation "w" => Ordered.matrix.width.eval E η
local notation "g" => Ordered.matrix.gates.eval E η
local notation "s" => M.add (M.add w (Small.num M 2)) g
local notation "i" => Ordered.output.eval E η

def env (z : M.Str) : Context M Seven := ScopedEnv.cons z η
def eval (d : ℕ) (z : M.Str) := M.bit ((C.trace d x).eval E (env M η z)) i
def target (a : ℕ) (invert : Bool) (z : M.Str) :=
  let p := Flip.divisible M w (Count.total M z w) a
  if invert then ¬p else p

theorem premise_iff (d ℓ N : ℕ) :
    (premise d ℓ N).Realize E η ↔ M.le (Small.num M N) w ∧ M.le g (Descent.pow M w ℓ) ∧
      M.lt i s ∧ Ordered.ac M D η d := by
  simp only [FeasibleLowerBounds.TermTime.Raw.premise,OpenFormula.Realize,Estimate.literal_spec,
    Descent.powTerm_spec,LFPNumTerm.eval,succ_le,Ordered.size_spec,Ordered.check_iff]

theorem mismatch_iff (d a : ℕ) (invert : Bool) (z : M.Str) :
    (mismatch d a invert).Realize E (env M η z) ↔
      M.le (M.len z) w ∧ ¬(eval M η d z ↔ target M η a invert z) := by
  simp only [mismatch,OpenFormula.Realize,LFPNumTerm.eval,Flip.eqv_iff,Flip.Task.target_iff]
  rfl

theorem depth (d : ℕ) (z : M.Str) (j : M.Num) :
    Ordered.depth M C (env M η z) d j ↔ Ordered.depth M D η d j := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [Ordered.depth,Ordered.depth]
    have e : Ordered.depth M C (env M η z) d = Ordered.depth M D η d :=
      funext fun k => propext (ih k)
    rw [e]
    rfl

theorem faithful {d : ℕ} (h : Ordered.ac M D η d) (z : M.Str) :
    Ordered.evaluates M D η z ((C.trace d x).eval E (env M η z)) := by
  have hc : Ordered.ac M C (env M η z) d :=
    ⟨h.1,fun j hj => (depth M η d z j).mpr (h.2 j hj)⟩
  exact Ordered.faithful M C _ d hc x

theorem agrees {d : ℕ} (h : Ordered.ac M D η d) (hi : M.lt i s)
    {z y : M.Str} (hy : Ordered.evaluates M D η z y) :
    eval M η d z ↔ M.bit y i :=
  Ordered.unique M D η h.1 (faithful M η h z) hy _ hi

def Computes (d a : ℕ) (invert : Bool) :=
  ∀ z : M.Str, M.le (M.len z) w → (eval M η d z ↔ target M η a invert z)

theorem no_circuit (d ℓ a : ℕ) (invert : Bool) (N : ℕ) :
    Meaning M (premise d ℓ N) (mismatch d a invert) ↔
      ∀ ρ : Context M Ordered.Six, (premise d ℓ N).Realize E ρ → ¬Computes M ρ d a invert := by
  unfold Meaning Computes
  exact forall_congr' fun ρ => imp_congr_right fun _ => by
    simp only [not_forall,exists_prop]
    exact exists_congr fun z => mismatch_iff M ρ d a invert z

theorem proof (d ℓ a : ℕ) (invert : Bool) (ha : 2 ≤ a) :
    ∃ N, Bound (sentence d ℓ a invert N) := by
  obtain ⟨N,h⟩ := Ordered.certify D Ordered.output d ℓ a invert ha
  refine ⟨N,finish (derive _ _ (by simp [Ordered.Six]) ?_)⟩
  intro B ρ hp
  have he := (Named.expanded d ℓ a invert B ρ N).mp (Ground.sound B ρ h) hp
  obtain ⟨hl,hy,hm⟩ := (Named.check_iff a invert B ρ _ _).mp he
  have hc := (premise_iff B ρ d ℓ N).mp hp
  exact ⟨_,(mismatch_iff B ρ d a invert _).mpr
    ⟨hl,fun bad => hm ((agrees B ρ hc.2.2.2 hc.2.2.1 hy).symm.trans bad)⟩⟩
end AC

def parity (d ℓ N : ℕ) := AC.sentence d ℓ 2 true N

theorem problem43 (d ℓ : ℕ) : ∃ N, Bound (parity d ℓ N) :=
  AC.proof d ℓ 2 true (by decide)

end FeasibleLowerBounds.Internal.Oliveira
