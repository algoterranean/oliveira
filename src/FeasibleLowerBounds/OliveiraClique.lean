module
public import FeasibleLowerBounds.OliveiraParity

/-! Problem 4.4 for binary monotone circuits. The existential variable is an adjacency matrix. Both simplicity and the disagreement are required of that matrix. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Binary
open Estimate Descent
abbrev Ten := Sort2.str :: Inputs.Args

def premise (ℓ N : ℕ) : OpenFormula Inputs.Args :=
  .and (.leNum (literal N) Inputs.width)
    (.and (Inputs.desc.valid Inputs.width) (.leNum Inputs.desc.H (powTerm Inputs.width ℓ)))

def sh : Sub Inputs.Args Ten := Sub.lift (fun i => .there i)
def w := sh.natT Inputs.width
def circuit : Description Ten :=
  ⟨sh.natT Inputs.desc.H,sh.strT Inputs.tag,sh.strT Inputs.left,sh.strT Inputs.right,
    sh.strT Inputs.firstOn,sh.strT Inputs.firstSet,sh.strT Inputs.secondOn,sh.strT Inputs.secondSet⟩
def graph : LFPStrTerm Ten := .svar .here

def mismatch (k : ℕ) : OpenFormula Ten :=
  .and (Graph.simpleTest w graph) (.not (Flip.eqv (circuit.yes w graph) (Graph.test k w graph)))

def sentence (ℓ k N : ℕ) := lower (premise ℓ N) (mismatch k)

variable (M : VPVModel.{0}) (η : Context M Inputs.Args)
local notation "E" => M.toLFPInterp
local notation "n" => Inputs.width.eval E η
local notation "J" => Inputs.desc.read M η

theorem premise_iff (ℓ N : ℕ) : (premise ℓ N).Realize E η ↔
    M.le (Small.num M N) n ∧ (J).valid n ∧ M.le (J).D.H (Descent.pow M n ℓ) := by
  simp only [premise,OpenFormula.Realize,literal_spec,Description.valid_spec,powTerm_spec]
  rfl

theorem mismatch_iff (k : ℕ) (G : M.Str) :
    (mismatch k).Realize E (ScopedEnv.cons G η) ↔ (J).error n k G := by
  simp only [mismatch,OpenFormula.Realize,Graph.simpleTest_iff,Flip.eqv_iff,
    Description.yes_spec,Graph.test_spec]
  rfl

def Computes (k : ℕ) (m : M.Num) (D : Board M) :=
  ∀ G : M.Str, Graph.simple M m G → (D.yes m G ↔ Graph.has M m G k)

theorem no_circuit (ℓ k N : ℕ) :
    Meaning M (premise ℓ N) (mismatch k) ↔
      ∀ m : M.Num, M.le (Small.num M N) m → ∀ D : Board M,
        D.valid m → M.le D.D.H (Descent.pow M m ℓ) → ¬Computes M k m D := by
  constructor
  · intro h m hn D hv hs he
    let ρ := Inputs.supply M m D
    have hp := (premise_iff M ρ ℓ N).mpr (by
      unfold ρ; rw [Inputs.width_eq,Inputs.read_eq]; exact ⟨hn,hv,hs⟩)
    obtain ⟨G,hG⟩ := h ρ hp
    have e := (mismatch_iff M ρ k G).mp hG
    unfold ρ at e
    rw [Inputs.width_eq,Inputs.read_eq] at e
    exact e.2 (he G e.1)
  intro h ρ hp
  obtain ⟨hn,hv,hs⟩ := (premise_iff M ρ ℓ N).mp hp
  have he := h _ hn _ hv hs
  unfold Computes at he
  simp only [not_forall,exists_prop] at he
  obtain ⟨G,hG⟩ := he
  exact ⟨G,(mismatch_iff M ρ k G).mpr hG⟩

theorem proof (ℓ : ℕ) : ∃ N, Bound (sentence ℓ (max 2 ℓ + 1) N) := by
  obtain ⟨N,hN⟩ := Inputs.fullPower_proof ℓ
  refine ⟨N,finish (derive _ _ (by simp [Inputs.Args]) ?_)⟩
  intro B ρ hp
  obtain ⟨hn,hv,hs⟩ := (premise_iff B ρ ℓ N).mp hp
  have he := (Inputs.fullPower_iff B ρ ℓ N).mp (Ground.sound B ρ hN) hn hv hs
  exact ⟨_,(mismatch_iff B ρ _ _).mpr he⟩

end Binary

theorem problem44_binary (ℓ : ℕ) : ∃ k ≥ 3, ∃ N, Bound (Binary.sentence ℓ k N) :=
  ⟨max 2 ℓ + 1,by omega,Binary.proof ℓ⟩

theorem parity_iff (A : Type) [L.Structure A] [A ⊨ Fragment] (d ℓ N : ℕ) :
    A ⊨ parity d ℓ N ↔
      ∀ η : Context (reduct A).internal Ordered.Six,
        (FeasibleLowerBounds.TermTime.Raw.premise d ℓ N).Realize (reduct A).internal.toLFPInterp η →
          ¬AC.Computes (reduct A).internal η d 2 true :=
  (lower_iff _ _ A (by simp [Ordered.Six])).trans (AC.no_circuit _ _ _ _ _ _)

theorem binary_iff (A : Type) [L.Structure A] [A ⊨ Fragment] (ℓ k N : ℕ) :
    A ⊨ Binary.sentence ℓ k N ↔
      let M := (reduct A).internal
      ∀ m : M.Num, M.le (Small.num M N) m → ∀ D : Board M,
        D.valid m → M.le D.D.H (Descent.pow M m ℓ) → ¬Binary.Computes M k m D :=
  (lower_iff _ _ A (by simp [Inputs.Args])).trans (Binary.no_circuit _ _ _ _)

end FeasibleLowerBounds.Internal.Oliveira
