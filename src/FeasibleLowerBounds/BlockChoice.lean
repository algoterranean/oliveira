module
public import FeasibleLowerBounds.BlockRanks

/-! A single sparse choice at model size. One integer score per support, without enumerating t-subsets. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Sparse
open Count Weighted.Data
abbrev Args := [Sort2.num,.num,.num,.str,.str]
abbrev Stage := Sort2.num :: .str :: Args
abbrev Trial := Sort2.num :: Stage
def index : LFPNumTerm Stage := .var .here
def saved : LFPStrTerm Stage := .svar (.there .here)
def length : LFPNumTerm Stage := .var (.there (.there .here))
def base : LFPNumTerm Stage := .var (.there (.there (.there .here)))
def height : LFPNumTerm Stage := .var (.there (.there (.there (.there .here))))
def active : LFPStrTerm Stage := .svar (.there (.there (.there (.there (.there .here)))))
def table : LFPStrTerm Stage :=
  .svar (.there (.there (.there (.there (.there (.there .here))))))

def card (a : LFPNumTerm Γ) (X Y : LFPStrTerm Γ) := Count.term (Count.combine true a X Y) a

def past (a b i : LFPNumTerm Γ) (X : LFPStrTerm Γ) := beforeTerm a X (.mul i b)
def available := Flip.minusTerm length active (past length base index active)
def block := Flip.minusTerm length (past length base (.add index .one) active)
  (past length base index active)

def cost (t : ℕ) : LFPNumTerm Trial :=
  let σ := Weighted.Data.shift (Γ := Stage)
  let n := σ.natT length
  let S := Link.rowTerm (σ.strT table) n (.var .here)
  term (σ.natT base) (card n S (σ.strT saved)) (card n S (σ.strT available)) t

def params (a b N : LFPNumTerm Γ) (A T : LFPStrTerm Γ) : Sub Args Γ :=
  ((((Sub.empty.pushS T).pushS A).pushN N).pushN b).pushN a

def args (a b N k : LFPNumTerm Γ) (A T Y : LFPStrTerm Γ) : Sub Stage Γ :=
  ((params a b N A T).pushS Y).pushN k

def next : Sub Stage Trial :=
  let σ := Weighted.Data.shift (Γ := Stage)
  args (σ.natT length) (σ.natT base) (σ.natT height) (.add (σ.natT index) .one)
    (σ.strT active) (σ.strT table) (Flip.put (σ.natT length) (σ.strT saved) (.var .here))

def scoreTerm (t : ℕ) := Partial.term (cost t) (powTerm length t) height Weighted.Data.same.tuple
def child (t : ℕ) := next.keep.natT (cost t)

variable (n b N : M.Num) (A T : M.Str) (t : ℕ) (i : M.Num) (Y : M.Str)
def data : Context M Args :=
  ScopedEnv.cons n (ScopedEnv.cons b (ScopedEnv.cons N (ScopedEnv.cons A (on M T))))
def stage : Context M Stage := ScopedEnv.cons i (ScopedEnv.cons Y (data M n b N A T))

local notation "η" => stage M n b N A T i Y
local notation "E" => M.toLFPInterp
local notation "X" => current M n A b i

def score := Partial.sum M (cost t) η (pow M n t) N
noncomputable def price (n b : M.Num) (A : M.Str) (t : ℕ) (i : M.Num) (Y S : M.Str) :=
  value M b (overlap M n S Y) (overlap M n S (future M n A b i)) t

theorem cost_eval (j : M.Num) : Partial.val M (cost t) η j =
    price M n b A t i Y (Link.row M T n j) := by
  rw [Partial.val,cost,term_spec]; rfl

theorem score_eval : (scoreTerm t).eval E η = score M n b N A T t i Y := by
  rw [scoreTerm,Partial.term_spec,(id_matches M η).tuple,powTerm_spec]
  rfl

theorem next_env (v : M.Num) :
    next.Matches E (ScopedEnv.cons v η)
      (stage M n b N A T (M.add i M.one) (Petal.extend M Y n v)) :=
  by
    let σ := Weighted.Data.shift (Γ := Stage)
    have h := Sub.empty_match M (ScopedEnv.cons (i := Sort2.num) v η)
    have h' := ((((h.pushS (σ.strT table)).pushS (σ.strT active)).pushN
      (σ.natT height)).pushN (σ.natT base)).pushN (σ.natT length)
    exact (h'.pushS (Flip.put (σ.natT length) (σ.strT saved) (.var .here))).pushN
      (.add (σ.natT index) .one)

theorem child_eval (v j : M.Num) :
    Partial.val M (child t) (ScopedEnv.cons v η) j =
      price M n b A t (M.add i M.one) (Petal.extend M Y n v) (Link.row M T n j) :=
  ((Sub.Matches.keep M (next_env M n b N A T i Y v) j).evalN _).trans (cost_eval ..)

theorem bound_price (S : M.Str) (hb : M.le b n) :
    M.le (price M n b A t i Y S) (pow M n t) :=
  cap M _ _ _ hb (Count.bounded M _ _) t

theorem price_small (hb : M.le b n) (hs : M.lt (score M n b N A T t i Y) (pow M b t))
    {j : M.Num} (hj : M.lt j N) :
    M.lt (overlap M n (Link.row M T n j) Y) (num M t) := by
  apply notLe M
  intro he
  have h := Partial.term_le M (cost t) η (pow M n t) N
    (fun j => by rw [cost_eval]; exact bound_price M _ _ _ _ _ _ _ hb) hj
  rw [cost_eval,price,Sparse.full M _ _ _ he] at h
  exact lt_not_le M hs h


def contained := ∀ v, M.lt v n → M.bit Y v → M.bit (before M n A (M.mul i b)) v

theorem charges (S : M.Str) (he : Count.total M X n = b) (hy : contained M n b A i Y)
    (hh : M.lt (overlap M n S Y) (num M t)) :
    Grid.Charges M X n (price M n b A t i Y S) (fun v =>
      price M n b A t (M.add i M.one) (Petal.extend M Y n v) S) := by
  let h := overlap M n S Y
  let m := overlap M n S (future M n A b (M.add i M.one))
  let a := overlap M n S X
  let p := value M b h m t
  let q := value M b (M.add h M.one) m t
  refine ⟨inter M n S X,p,q,?_,?_,?_⟩
  · rw [he,mulComm M p,mulComm M q,price,future_split]
    exact increase M b h m a hh
  · intro v _ hx hn
    have hv := ((current_iff ..).mp hx).1
    have hS : ¬M.bit S v := fun e => hn ((and_iff ..).mpr ⟨hv,e,hx⟩)
    rw [price,overlap_skip M n _ hS]
    exact reflN _ _
  intro v hv hx ht
  have hS := ((and_iff ..).mp ht).2.1
  have hn : ¬M.bit Y v := fun h => ((current_iff ..).mp hx).2.2 (hy v hv h)
  rw [price,overlap_extend M n hv hn hS,addComm M p q]
  exact M.b8 _ _

theorem sub_eq (hbn : M.le b n) (v : M.Num) :
    Grid.sub M (child t) η (pow M n t) N v =
    score M n b N A T t (M.add i M.one) (Petal.extend M Y n v) := by
  let ξ := stage M n b N A T (M.add i M.one) (Petal.extend M Y n v)
  let z := ScopedEnv.cons (i := Sort2.num) v η
  have tr := (Partial.track M (child t) z (pow M n t)).eq (Partial.track M (cost t) ξ (pow M n t))
  refine Definable.upto M tr N ?_ ?_ N (reflN M _)
  · rw [Partial.zero,Partial.zero]
  intro j _ ih
  have he (k) : Partial.val M (child t) z k = Partial.val M (cost t) ξ k :=
    (Sub.Matches.keep M (next_env M n b N A T i Y v) k).evalN _
  have hb : M.le b n → ∀ k, M.le (Partial.val M (cost t) ξ k) (pow M n t) := by
    intro h k
    unfold ξ
    rw [cost_eval]; exact bound_price M _ _ _ _ _ _ _ h
  rw [Partial.succ M _ _ _ j (by intro k; rw [he]; exact hb hbn _),
    Partial.succ M _ _ _ j (hb hbn),ih,he]

theorem choose (hb : M.le M.one b) (ha : M.le (M.mul b b) (Count.total M A n)) (hi : M.lt i b)
    (hy : contained M n b A i Y) (hs : M.lt (score M n b N A T t i Y) (pow M b t)) :
    ∃ v, M.lt v n ∧ M.bit X v ∧
      M.lt (score M n b N A T t (M.add i M.one) (Petal.extend M Y n v)) (pow M b t) := by
  have hbn := M.le_trans (mulLower M hb b) (M.le_trans ha (Count.bounded M _ _))
  have he := current_size M n A b i ha hi
  have hf (v j : M.Num) : M.le (Partial.val M (child t) (ScopedEnv.cons v η) j) (pow M n t) := by
    rw [child_eval]
    exact bound_price M _ _ _ _ _ _ _ hbn
  have hg (j) : M.le (Partial.val M (cost t) η j) (pow M n t) := by
    rw [cost_eval]
    exact bound_price M _ _ _ _ _ _ _ hbn
  have h := Grid.average M (child t) η X (pow M n t) N n hf (cost t) η hg (by
    intro j hj
    simp only [child_eval,cost_eval]
    exact charges M _ _ _ _ _ _ _ he hy (price_small M _ _ _ _ _ _ _ _ hbn hs hj))
  have h0 : M.le M.one (Count.total M X n) := by rwa [he]
  obtain ⟨v,hv,hx,hl⟩ := Grid.find M _ _ _ _ _ _ hf (leLt M h (mulStrictL M h0 hs))
  rw [sub_eq M n b N A T t i Y hbn] at hl
  exact ⟨v,hv,hx,hl⟩


end Sparse


end FeasibleLowerBounds.Internal.Restriction
