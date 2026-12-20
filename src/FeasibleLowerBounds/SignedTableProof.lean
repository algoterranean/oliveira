module
public import FeasibleLowerBounds.SignedIteration

/-! PV₁ proves the signed table compressor reaches all link bounds, with an explicit storage bound. This statement concerns the table before clean petals have been assigned. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace SignedReduce
open Layer Layers Reduce

def premise (q : ℕ) : OpenFormula Layer.Args :=
  .and (.leNum (.add .one .one) need)
    (.and (.leNum (.len table) (.mul height n)) (check q).toOpen)

def finalTest (q : ℕ) : OpenFormula Stage :=
  .and (ok q) (.and (ready q) (.leNum heightAt
    (.mul (literal (q+1)) (sh.natT (Layer.bound q)))))

def claim (q : ℕ) : OpenFormula Layer.Args :=
  let σ := Sub.pushN height (Sub.pushS (output q) Weighted.Data.same)
  .imp (premise q) (σ.propT (finalTest q))

variable (T : M.Str) (w N r P : M.Num) (q : ℕ)
local notation "E" => M.toLFPInterp
local notation "ρ" => data M T w N r P

theorem final_iff (k : M.Num) (X : M.Str) :
    (finalTest q).Realize E (args M T w N r P k X) ↔
    valid M w N r P q k X ∧ done M w N r P q X ∧
      M.le (h M w N X) (M.mul (num M (q+1)) (pow M (M.mul r P) q)) := by
  have he : sh.Matches E (args M T w N r P k X) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  apply and_congr
  · exact (Branch.flag_iff M (ok q) _).symm.trans (valid_iff M T w N r P q k X)
  apply and_congr (ready_iff M T w N r P q k X)
  simp only [OpenFormula.Realize,LFPNumTerm.eval,literal_spec,he.evalN,Layer.bound,powTerm_spec]
  rfl

theorem correct (hr : r = M.mul (num M 2) (num M q)) (hq : 1 ≤ q) :
    (claim q).Realize E ρ := by
  intro ha
  have hp : M.lt M.one P := (succ_le M).mp ha.1
  have hs : M.le (M.len T) (M.mul N w) := ha.2.1
  have ht := (check_iff M T w N r P q).mp ((M.realize_toOpen _ _).mp ha.2.2)
  have hA : M.le M.one (M.mul r P) := by
    rw [hr]
    exact M.le_trans hp.1 (mulLower M
      (M.le_trans (numPos M hq) (mulLower M (numPos M (by decide)) _)) _)
  obtain ⟨_,hh,hl⟩ := complete M T w N r P q hr hp ht hs
  apply (((Weighted.Data.id_matches M ρ).pushS (output q)).pushN height).realize _ |>.mpr
  apply (final_iff M T w N r P q N _).mpr
  refine ⟨?_,(clean_links M _ _ _ _ _ q).mpr hl,storage M _ _ _ r P q hA hh hl⟩
  rw [output_spec]
  exact invariant M T w N r P q hr hp ht hs N

/-- Supply arbitrary terms for the table, column count, row count and
petal demand. Only the width bound is fixed externally. -/
def inputs (q : ℕ) (X : LFPStrTerm Γ) (a b p : LFPNumTerm Γ) : Sub Layer.Args Γ :=
  (((((Sub.empty.pushS X).pushN p).pushN (.mul (literal 2) (literal q))).pushN b).pushN a)

def statement (q : ℕ) (X : LFPStrTerm Γ) (a b p : LFPNumTerm Γ) :=
  (inputs q X a b p).propT (claim q)

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem proof (hq : 1 ≤ q) (hΓ : ∀ s ∈ Γ, s = Sort2.str)
    (X : LFPStrTerm Γ) (a b p : LFPNumTerm Γ) :
    Proves PV₁ (sentence (statement q X a b p)) := by
  apply FirstOrderProof.Proves.mono _ fragment_subset
  apply lift_proof hΓ
  apply Ground.complete
  intro A η
  let R : LFPNumTerm Γ := .mul (literal 2) (literal q)
  have e : R.eval A.toLFPInterp η = A.mul (num A 2) (num A q) := by
    simp only [R,LFPNumTerm.eval,literal_spec]
  apply ((((((Sub.empty_match A η).pushS X).pushN p).pushN R).pushN b).pushN a).realize _ |>.mpr
  exact correct A _ _ _ _ _ q e hq

abbrev Markers := [Sort2.str,.str,.str,.str]

def formula (q : ℕ) : OpenFormula Markers :=
  statement q (.svar .here) (.len (.svar (.there .here)))
    (.len (.svar (.there (.there .here)))) (.len (.svar (.there (.there (.there .here)))))

theorem table_proof (hq : 1 ≤ q) : Proves PV₁ (sentence (formula q)) :=
  proof q hq (by simp [Markers]) _ _ _ _

end SignedReduce

end FeasibleLowerBounds.Internal.Restriction
