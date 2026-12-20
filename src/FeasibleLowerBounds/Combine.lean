module
public import FeasibleLowerBounds.Bank

/-! A register-to-register gate computation. The compression workspace and color requests are determined by the two inputs. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Combine
open Bank Observe Reduce Simulation

def source (W C R P : LFPNumTerm Γ) (S T : LFPStrTerm Γ) : Sub Raw.Args Γ :=
  let k := LFPNumTerm.mul C W
  Sub.pushN W (Sub.pushN (Register.readTerm k C S) (Sub.pushN (Register.readTerm k C T)
    (Sub.pushN R (Sub.pushN P (Sub.pushN C (Sub.pushS (Register.getTerm k S)
      (Sub.pushS (Register.getTerm k T) Sub.empty)))))))

def term (q : ℕ) (d : Bool) (W C R P : LFPNumTerm Γ) (S T : LFPStrTerm Γ) :=
  let σ := source W C R P S T
  Bank.finish q W (σ.natT (Raw.op d).height) C R P (σ.strT (Raw.op d).packed)

variable (M : VPVModel.{u}) (w C r P : M.Num) (q : ℕ) (d : Bool) (S T : M.Str)

def input := Raw.data M (rows M w C S) (rows M w C T) w (h M w C S) (h M w C T) r P C

def raw := (Raw.op d).table M (input M w C r P S T)
def size := (Raw.op d).h M (input M w C r P S T)
def result := store M w C r P q (raw M w C r P d S T) (size M w C r P d S T)

def safe (K : M.Str) :=
  Raw.safe M (rows M w C S) (rows M w C T) w (h M w C S) (h M w C T) r K

def requests (G : M.Str) :=
  Simulation.requests M w G (raw M w C r P d S T) (size M w C r P d S T) r P q

theorem source_spec (W B R H : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) (ρ : Context M Γ) :
    (source W B R H X Y).Matches M.toLFPInterp ρ
      (input M (W.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ) (R.eval M.toLFPInterp ρ)
        (H.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ)) := by
  let k := LFPNumTerm.mul B W
  have hs := ((Sub.empty_match M ρ).pushS (Register.getTerm k Y)).pushS (Register.getTerm k X)
  exact ((((((hs.pushN B).pushN H).pushN R).pushN (Register.readTerm k B Y)).pushN
    (Register.readTerm k B X)).pushN W)

theorem term_spec (W B R H : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term q d W B R H X Y).eval M.toLFPInterp ρ =
      result M (W.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ) (R.eval M.toLFPInterp ρ)
        (H.eval M.toLFPInterp ρ) q d (X.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ) := by
  have hs := source_spec M W B R H X Y ρ
  rw [term,finish_spec,hs.evalS,hs.evalN]
  rfl

theorem length :
    M.le (M.len (raw M w C r P d S T)) (M.mul (size M w C r P d S T) w) := by
  cases d <;> exact Candidates.length _ M _

variable (hp : Params M C r P q) (hs : good M w C r P q S) (ht : good M w C r P q T)

include hp in
theorem slots : M.le (size M w C r P d S T) (M.mul C C) :=
  Raw.capacity M _ _ _ _ _ _ _ _ _ (height_le M w C S) (height_le M w C T) hp.enough

include hs ht in
theorem regular : Family.regular M (raw M w C r P d S T) w (size M w C r P d S T) r :=
  Raw.regular M _ _ _ _ _ _ P C d hs.1 ht.1

include hp hs ht

theorem saved : Saved M w C r P q (result M w C r P q d S T) :=
  Bank.saved M w C r P q _ _ hp (regular M w C r P q d S T hs ht) (length M w C r P d S T)

theorem positive (K : M.Str) (hk : safe M w C r S T K)
    (hg : Raw.gate d (view M w C (included M w K) S) (view M w C (included M w K) T)) :
    view M w C (included M w K) (result M w C r P q d S T) :=
  Bank.positive M w C r P q _ _ hp (regular M w C r P q d S T hs ht)
    (length M w C r P d S T) K (Raw.positive M _ _ _ _ _ _ P C K d
      (height_le M w C S) (height_le M w C T) hk hg)

theorem negative (G : M.Str) (hg : requests M w C r P q d S T G)
    (hx : view M w C (clique M w G) (result M w C r P q d S T)) :
    Raw.gate d (view M w C (clique M w G) S) (view M w C (clique M w G) T) :=
  Raw.negative M _ _ _ _ _ r P C G d (height_le M w C S) (height_le M w C T)
    (Bank.negative M w C r P q _ _ hp (regular M w C r P q d S T hs ht)
      (length M w C r P d S T) G hg hx)

end Combine

end Internal
end FeasibleLowerBounds
