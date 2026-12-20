module
public import FeasibleLowerBounds.Source

/-! Source banks. An enabled row contains an unordered pair of vertices or the empty set. A disabled row is false. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Source
open Link Simulation Observe

abbrev Args := [Sort2.num,.num,.str,.str,.str]
abbrev Stage := Sort2.num :: Args

def pos : LFPNumTerm Stage := .var .here
def W : LFPNumTerm Stage := .var (.there .here)
def B : LFPNumTerm Stage := .var (.there (.there .here))
def enabled : OpenFormula Stage := .bit (.svar (.there (.there (.there .here)))) pos
def vertexSet : LFPStrTerm Stage := rowTerm (.svar (.there (.there (.there (.there .here))))) W pos
def graph : LFPStrTerm Stage := .svar (.there (.there (.there (.there (.there .here)))))
def number := LFPNumTerm.len (Signal.word enabled)

def build := Register.putTerm (.mul B W) number vertexSet
def truth := Signal.word (.and enabled (checkRow graphTest W vertexSet graph))

structure ListIn (M : VPVModel.{u}) where
  mask : M.Str
  entries : M.Str

variable (M : VPVModel.{u}) (w C r P : M.Num) (q : ℕ) (X : ListIn M) (G : M.Str)

def data : Context M Args :=
  ScopedEnv.cons w (ScopedEnv.cons C (ScopedEnv.cons X.mask (ScopedEnv.cons X.entries (Count.on M G))))

def vertices (i : M.Num) := row M X.entries w i
def valid (i : M.Num) := M.bit X.mask i → legal M w (vertices M w X i)
def bank (H : M.Num) :=
  Tabulate.table build M (data M w C X (Count.empty M)) (Reduce.cap M w C) H
def bits (H : M.Num) := Tabulate.table truth M (data M w M.zero X G) M.one H

theorem indicator (φ : OpenFormula Γ) (ρ : Context M Γ) :
    M.len ((Signal.word φ).eval M.toLFPInterp ρ) = M.one ↔ φ.Realize M.toLFPInterp ρ := by
  let S := (Signal.word φ).eval M.toLFPInterp ρ
  have h := Signal.short M φ ρ
  rw [← Signal.word_spec]
  constructor
  · intro he
    exact M.l2 S M.zero (by rw [zeroAdd]; exact he.symm)
  · intro hb
    exact M.b7 _ _ h (one_le M (Ne.symm (M.l1 _ _ hb).2))

variable (H i : M.Num)
local notation "ρ" => ScopedEnv.cons i (data M w C X (Count.empty M))

def record := build.eval M.toLFPInterp ρ

theorem record_saved (hp : Bank.Params M C r P q) (hx : valid M w X i) :
    Bank.Saved M w C r P q (record M w C X i) := by
  apply saved M w C r P q hp (S := vertices M w X i) (m := number.eval M.toLFPInterp ρ)
    (Compact.row_short _ _ _ _) (Signal.short M enabled ρ)
  intro h
  exact hx ((indicator M enabled ρ).mp h)

theorem bank_at (hp : Bank.Params M C r P q) (hi : M.lt i H) (hx : valid M w X i) :
    row M (bank M w C X H) (Reduce.cap M w C) i = record M w C X i :=
  Tabulate.atRow build M _ _ _ hi (record_saved M w C r P q X i hp hx).fits

theorem view_at (hp : Bank.Params M C r P q) (hi : M.lt i H) (hx : valid M w X i)
    (A : M.Str → Prop) :
    view M w C A (row M (bank M w C X H) (Reduce.cap M w C) i) ↔
      M.bit X.mask i ∧ A (vertices M w X i) := by
  rw [bank_at M w C r P q X H i hp hi hx]
  exact (view_iff M w C (m := number.eval M.toLFPInterp ρ) hp.enough.1
    (Compact.row_short M w X.entries i) (Signal.short M enabled ρ) A).trans
      (and_congr (indicator M enabled ρ) Iff.rfl)

theorem bits_at (hi : M.lt i H) :
    Signal.on M (row M (bits M w X G H) M.one i) ↔
    M.bit X.mask i ∧ clique M w G (vertices M w X i) := by
  rw [bits,Tabulate.atRow truth M (data M w M.zero X G) _ _ hi (Signal.short _ _ _),truth,Signal.word_spec]
  exact and_congr Iff.rfl (checkRow_spec M _ _ _ _ (graph_spec _ _ _))


def array (f : LFPStrTerm Stage) (a b n v : LFPNumTerm Γ) (F Z E : LFPStrTerm Γ) :=
  LFPStrTerm.compStr Matrix.cap (Matrix.code (Tabulate.test f)) (.consNum v (.consNum n
    (.consNum a (.consNum b (.consStr F (.consStr Z (.consStr E .nil)))))))

def bankTerm (a b n : LFPNumTerm Γ) (F Z : LFPStrTerm Γ) :=
  array build a b n (GateScan.stride a b) F Z (Partial.ones .zero)

def bitsTerm (a n : LFPNumTerm Γ) (F Z E : LFPStrTerm Γ) :=
  array truth a .zero n .one F Z E

theorem bank_spec (a b n : LFPNumTerm Γ) (F Z : LFPStrTerm Γ) (η : Context M Γ) :
    (bankTerm a b n F Z).eval M.toLFPInterp η =
      bank M (a.eval M.toLFPInterp η) (b.eval M.toLFPInterp η)
        ⟨F.eval M.toLFPInterp η,Z.eval M.toLFPInterp η⟩ (n.eval M.toLFPInterp η) := rfl

theorem bits_spec (a n : LFPNumTerm Γ) (F Z E : LFPStrTerm Γ) (η : Context M Γ) :
    (bitsTerm a n F Z E).eval M.toLFPInterp η =
      bits M (a.eval M.toLFPInterp η) ⟨F.eval M.toLFPInterp η,Z.eval M.toLFPInterp η⟩
        (E.eval M.toLFPInterp η) (n.eval M.toLFPInterp η) := rfl

end Source

end Internal
end FeasibleLowerBounds
