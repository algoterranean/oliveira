module
public import FeasibleLowerBounds.Fold

/-! Validity at every gate and the designated output by open strong induction on the internal topological order. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace GateScan
open Bank Link Reduce

abbrev Meta := [Sort2.num,.num,.num,.num]
abbrev Pair := Sort2.str :: .str :: Meta

def field (W B R H : LFPNumTerm Γ) : Sub Meta Γ :=
  Sub.pushN W (Sub.pushN B (Sub.pushN R (Sub.pushN H Sub.empty)))

def ops (q : ℕ) : Fold.Ops Meta := fun d =>
  let W := LFPNumTerm.var (Γ := Pair) (.there (.there .here))
  let B := LFPNumTerm.var (Γ := Pair) (.there (.there (.there .here)))
  let R := LFPNumTerm.var (Γ := Pair) (.there (.there (.there (.there .here))))
  let H := LFPNumTerm.var (Γ := Pair) (.there (.there (.there (.there (.there .here)))))
  Combine.term q d W B R H (.svar .here) (.svar (.there .here))

def stride (W B : LFPNumTerm Γ) :=
  LFPNumTerm.add (.add (.mul B W) B) .one

def term (q : ℕ) (W B R H s : LFPNumTerm Γ) (tag L U A Z : LFPStrTerm Γ) :=
  Fold.term (ops q) s (stride W B) tag L U A Z (field W B R H)

variable (M : VPVModel.{u}) (w C r P : M.Num) (q : ℕ)
def contextOf : Context M Meta := ScopedEnv.cons w (ScopedEnv.cons C (num2 M r P))

theorem field_spec (W B R H : LFPNumTerm Γ) (ρ : Context M Γ) :
    (field W B R H).Matches M.toLFPInterp ρ
      (contextOf M (W.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ)
        (R.eval M.toLFPInterp ρ) (H.eval M.toLFPInterp ρ)) :=
  ((((Sub.empty_match M ρ).pushN H).pushN R).pushN B).pushN W

theorem operate (d : Bool) (A B : M.Str) :
    Fold.operate (ops q) (contextOf M w C r P) d A B = Combine.result M w C r P q d A B := by
  rw [Fold.operate,ops,Combine.term_spec]
  rfl

theorem open_good (T : M.Str) : Definable M
    (fun i => good M w C r P q (row M T (cap M w C) i)) := by
  let Γ := [Sort2.num,.str,.num,.num,.num,.num]
  let W := LFPNumTerm.var (Γ := Γ) (.there (.there .here))
  let B := LFPNumTerm.var (Γ := Γ) (.there (.there (.there .here)))
  let R := LFPNumTerm.var (Γ := Γ) (.there (.there (.there (.there .here))))
  let H := LFPNumTerm.var (Γ := Γ) (.there (.there (.there (.there (.there .here)))))
  let t := rowTerm (.svar (.there .here)) (stride W B) (.var .here)
  refine ⟨.str :: Meta,ScopedEnv.cons T (contextOf M w C r P),well q W B R H t,fun i => ?_⟩
  rw [well_spec]
  rfl

variable (D : Net M) (X Y : M.Str)

def run := Fold.run (ops q) D (cap M w C) X Y (contextOf M w C r P)

theorem term_spec (W B R H s : LFPNumTerm Γ) (F L U A Z : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term q W B R H s F L U A Z).eval M.toLFPInterp ρ =
      run M (W.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ)
        (R.eval M.toLFPInterp ρ) (H.eval M.toLFPInterp ρ) q
        ⟨s.eval M.toLFPInterp ρ,F.eval M.toLFPInterp ρ,L.eval M.toLFPInterp ρ,U.eval M.toLFPInterp ρ⟩
        (A.eval M.toLFPInterp ρ) (Z.eval M.toLFPInterp ρ) := by
  rw [term,Fold.term_spec _ _ _ _ _ _ _ _ _ _ _ (field_spec M W B R H ρ)]
  rfl

local notation "V" => cap M w C
local notation "T" => run M w C r P q D X Y
local notation "Ok" => good M w C r P q

def lhs (i : M.Num) := D.lhs V X T i
def rhs (i : M.Num) := D.rhs V Y T i
def out := D.out V X T
def gate (i : M.Num) := row M T V i

def sources :=
  (∀ i, M.le i D.H → Ok (row M X V i)) ∧ (∀ i, M.lt i D.H → Ok (row M Y V i))

local notation "A" => lhs M w C r P q D X Y
local notation "B" => rhs M w C r P q D X Y
local notation "Z" => gate M w C r P q D X Y

variable (hp : Params M C r P q) (hs : sources M w C r P q D X Y)

include hs in
theorem inputs (i : M.Num) (hi : M.lt i D.H) (ih : ∀ j, M.lt j i → Ok (Z j)) :
    Ok (A i) ∧ Ok (B i) :=
  ⟨Wire.casesOn M D.H V D.L X T i Ok ih (hs.1 i hi.1),
   Wire.casesOn M D.H V D.R Y T i Ok ih (hs.2 i hi)⟩

include hp in
theorem step (i : M.Num) (hi : M.lt i D.H) (ha : Ok (A i)) (hb : Ok (B i)) :
    Z i = Combine.result M w C r P q (D.op i) (A i) (B i) ∧ Ok (Z i) := by
  have saved := Combine.saved M w C r P q (D.op i) (A i) (B i) hp ha hb
  have he := Fold.exact_row (ops q) D V X Y (contextOf M w C r P) hi (by
    dsimp only
    rw [operate]
    exact saved.fits)
  dsimp only at he
  rw [operate] at he
  have he' : Z i = Combine.result M w C r P q (D.op i) (A i) (B i) := he
  exact ⟨he',he'.symm ▸ saved.valid⟩

include hp hs

theorem all_good : ∀ i, M.lt i D.H → Ok (Z i) := by
  apply strong M (open_good M w C r P q T) D.H
  intro i hi ih
  obtain ⟨ha,hb⟩ := inputs M w C r P q D X Y hs i hi ih
  exact (step M w C r P q D X Y hp i hi ha hb).2

theorem records {i : M.Num} (hi : M.lt i D.H) : Ok (A i) ∧ Ok (B i) :=
  inputs M w C r P q D X Y hs i hi fun j hj =>
    all_good M w C r P q D X Y hp hs j (ltLe M hj hi.1)

theorem equation {i : M.Num} (hi : M.lt i D.H) :
    Z i = Combine.result M w C r P q (D.op i) (A i) (B i) := by
  obtain ⟨ha,hb⟩ := records M w C r P q D X Y hp hs hi
  exact (step M w C r P q D X Y hp i hi ha hb).1

theorem output_good : Ok (out M w C r P q D X Y) :=
  Wire.casesOn M D.H V D.L X T D.H Ok (all_good M w C r P q D X Y hp hs)
    (hs.1 _ (reflN _ _))

end GateScan

end Internal
end FeasibleLowerBounds
