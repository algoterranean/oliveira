module
public import FeasibleLowerBounds.Regular

/-! A bounded string register holding a matrix and a height. The height is a marker in a disjoint interval. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Register
variable (M : VPVModel.{u})

def payload : OpenFormula [.num,.num,.str] :=
  .bit (.svar (.there (.there .here))) (.var .here)

def marker : OpenFormula [.num,.num,.num,.str] :=
  let i := LFPNumTerm.var (Γ := [.num,.num,.num,.str]) .here
  let k := LFPNumTerm.var (Γ := [.num,.num,.num,.str]) (.there .here)
  let h := LFPNumTerm.var (Γ := [.num,.num,.num,.str]) (.there (.there .here))
  let T := LFPStrTerm.svar (Γ := [.num,.num,.num,.str]) (.there (.there (.there .here)))
  .or (.and (.and (.leNum i k) (.not (.eqNum i k))) (.bit T i)) (.eqNum i (.add k h))

def marked : OpenFormula [.num,.num,.num,.str] :=
  .bit (.svar (.there (.there (.there .here)))) (.add (.var (.there .here)) (.var .here))

def limit : L2NumTerm [.num,.num,.str] := .add (.add (.var .here) (.var (.there .here))) .one

def putTerm (k h : LFPNumTerm Γ) (T : LFPStrTerm Γ) :=
  LFPStrTerm.compStr limit marker (.consNum k (.consNum h (.consStr T .nil)))

def getTerm (k : LFPNumTerm Γ) (X : LFPStrTerm Γ) :=
  LFPStrTerm.compStr (.var .here) payload (.consNum k (.consStr X .nil))

def readTerm (k m : LFPNumTerm Γ) (X : LFPStrTerm Γ) :=
  LFPNumTerm.minNum (.var (.there .here)) marked (.consNum k (.consNum m (.consStr X .nil)))

variable (k m h : M.Num) (T : M.Str)

def put := M.compStrVal limit marker (ScopedEnv.cons k (ScopedEnv.cons h (Count.on M T)))
def get := M.compStrVal (.var .here) payload (ScopedEnv.cons k (Count.on M T))
def read := M.minNumVal (.var (.there .here)) marked
  (ScopedEnv.cons k (ScopedEnv.cons m (Count.on M T)))

theorem put_spec (a b : LFPNumTerm Γ) (X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (putTerm a b X).eval M.toLFPInterp ρ = put M (a.eval M.toLFPInterp ρ)
      (b.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) := rfl

theorem get_spec (a : LFPNumTerm Γ) (X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (getTerm a X).eval M.toLFPInterp ρ = get M (a.eval M.toLFPInterp ρ)
      (X.eval M.toLFPInterp ρ) := rfl

theorem read_spec (a b : LFPNumTerm Γ) (X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (readTerm a b X).eval M.toLFPInterp ρ = read M (a.eval M.toLFPInterp ρ)
      (b.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) := rfl

theorem bits (i : M.Num) :
    M.bit (put M k h T) i ↔ M.lt i (M.add (M.add k h) M.one) ∧
      ((M.lt i k ∧ M.bit T i) ∨ i = M.add k h) := M.compStr_bit _ _ _ _

theorem size (hle : M.le h m) :
    M.le (M.len (put M k h T)) (M.add (M.add k m) M.one) :=
  M.le_trans (M.compStr_len_le _ _ _) (addOneMono M (addMono M (reflN M k) hle))

theorem get_put (ht : M.le (M.len T) k) : get M k (put M k h T) = T := by
  apply M.str_ext
  intro i
  have he : M.bit (get M k (put M k h T)) i ↔ M.lt i k ∧ M.bit (put M k h T) i :=
    M.compStr_bit _ _ _ _
  rw [he,bits]
  constructor
  · rintro ⟨hl,_,hh|hh⟩
    · exact hh.2
    · exact ((ltLe M hl (M.b8 k h)).2 hh).elim
  · intro hi
    have hl := ltLe M (M.l1 _ _ hi) ht
    exact ⟨hl,(M.b11 _ _).mp (M.le_trans hl.1 (M.b8 _ _)),Or.inl ⟨hl,hi⟩⟩

theorem indicator (i : M.Num) : M.bit (put M k h T) (M.add k i) ↔ i = h := by
  rw [bits]
  constructor
  · rintro ⟨_,hh|hh⟩
    · exact (hh.1.2 (M.b7 _ _ hh.1.1 (M.b8 k i))).elim
    · exact addCancelL _ hh
  · rintro rfl
    exact ⟨succN M _,Or.inr rfl⟩

theorem read_put (hle : M.le h m) : read M k m (put M k h T) = h := by
  let η : Context M [.num,.num,.str] :=
    ScopedEnv.cons k (ScopedEnv.cons m (Count.on M (put M k h T)))
  let t : L2NumTerm [.num,.num,.str] := .var (.there .here)
  let i := read M k m (put M k h T)
  by_cases hl : M.lt i m
  · exact (indicator M k h T i).mp (M.minNum_sat t marked η hl)
  have he : i = m := by
    by_contra hn
    exact hl ⟨M.minNum_le t marked η,hn⟩
  by_contra hn
  have hx : M.lt h i := by rw [he]; exact ⟨hle,fun e => hn (he.trans e.symm)⟩
  exact M.minNum_minimal t marked η h hx ((indicator M k h T h).mpr rfl)

end Register

end Internal
end FeasibleLowerBounds
