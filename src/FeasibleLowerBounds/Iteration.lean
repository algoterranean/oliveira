module
public import FeasibleLowerBounds.Register

/-! A single VPV recursion implementing the entire compression phase at one gate. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Reduce
open Layer Layers Family Register
abbrev Stage := Sort2.num :: .str :: Layer.Args

def sh : Sub Layer.Args Stage := Sub.lift (fun v => .there (.there v))
def buf : LFPStrTerm Stage := .svar (.there .here)
def span : LFPNumTerm Stage := .mul (sh.natT height) (sh.natT n)
def heightAt := readTerm span (sh.natT height) buf
def tableAt := getTerm span buf

def curr : Sub Layer.Args Stage :=
  Sub.pushN (sh.natT n) (Sub.pushN heightAt (Sub.pushN (sh.natT rank)
    (Sub.pushN (sh.natT need) (Sub.pushS tableAt (Sub.lift (fun v => nomatch v) : Sub [] Stage)))))

def hTerm (q : ℕ) :=
  Compact.heightTerm n height table (normalize (pick core (layers q))) (pick petals (layers q))

def tTerm (q : ℕ) :=
  Compact.replaceTerm n height table (normalize (pick core (layers q))) (pick petals (layers q))

def ready (q : ℕ) := curr.propT (clean (layers q))

def prog (q : ℕ) : Loop Layer.Args where
  init := putTerm (.mul height n) height table
  step := Branch.cond (ready q) buf
    (putTerm span (curr.natT (hTerm q)) (curr.strT (tTerm q)))
  cap := .add (.add (.mul (.var (.there (.there .here))) (.var (.there .here)))
    (.var (.there (.there .here)))) .one

def ok (q : ℕ) : OpenFormula Stage :=
  let N := sh.natT height
  .and (.leNum (.len buf) (.add (.add span N) .one))
    (.and (.leNum heightAt N)
      (.and (curr.propT check.toOpen)
        (.imp (.not (ready q)) (.leNum (.add (.var .here) heightAt) N))))

def asBounded (φ : OpenFormula Γ) : Sigma0BFormula Γ :=
  .and (.leNum (Branch.flag φ) .one) (.not (.eqNum (Branch.flag φ) .one))

variable (M : VPVModel.{u}) (T : M.Str) (w N r P : M.Num) (q : ℕ)

def h (X : M.Str) := read M (M.mul N w) N X
def rows (X : M.Str) := get M (M.mul N w) X
def cap := M.add (M.add (M.mul N w) N) M.one
def done (X : M.Str) := clear M (rows M w N X) w (h M w N X) r P q

def valid (k : M.Num) (X : M.Str) :=
  M.le (M.len X) (cap M w N) ∧ M.le (h M w N X) N ∧
  regular M (rows M w N X) w (h M w N X) r ∧
  (¬done M w N r P q X → M.le (M.add k (h M w N X)) N)

def args (k : M.Num) (X : M.Str) : Context M Stage :=
  ScopedEnv.cons k (ScopedEnv.cons X (data M T w N r P))

theorem curr_spec (k : M.Num) (X : M.Str) :
    curr.Matches M.toLFPInterp (args M T w N r P k X)
      (data M (rows M w N X) w (h M w N X) r P) := by
  have hh : (Sub.lift (fun v => nomatch v) : Sub [] Stage).Matches M.toLFPInterp
      (args M T w N r P k X) ScopedEnv.empty :=
    ⟨(fun i => nomatch i),(fun i => nomatch i)⟩
  exact ((((hh.pushS tableAt).pushN (sh.natT need)).pushN
    (sh.natT rank)).pushN heightAt).pushN (sh.natT n)

theorem ready_iff (k : M.Num) (X : M.Str) :
    (ready q).Realize M.toLFPInterp (args M T w N r P k X) ↔ done M w N r P q X :=
  (curr_spec M T w N r P k X).realize _

theorem valid_iff (k : M.Num) (X : M.Str) :
    Loop.holds M (asBounded (ok q)) (data M T w N r P) k X ↔ valid M w N r P q k X := by
  apply (Branch.flag_iff M (ok q) (args M T w N r P k X)).trans
  have he := ((curr_spec M T w N r P k X).realize check.toOpen).trans
    ((M.realize_toOpen _ _).trans (check_iff M _ _ _ _ _))
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr he
    (imp_congr (ready_iff M T w N r P q k X).not Iff.rfl)))

def update (k : M.Num) (X : M.Str) :=
  (prog q).update M (data M T w N r P) k X

theorem freeze {X : M.Str} (k : M.Num) (hx : done M w N r P q X) :
    update M T w N r P q k X = X := by
  unfold update Loop.update
  simp only [prog]
  apply Branch.cond_yes M (ready q) (args M T w N r P k X)
  exact (ready_iff M T w N r P q k X).mpr hx

theorem active {X : M.Str} (k : M.Num) (hx : ¬done M w N r P q X) :
    let S := rows M w N X
    let m := h M w N X
    update M T w N r P q k X =
      put M (M.mul N w) (newN M S w m r P q) (result M S w m r P q) := by
  have hh := curr_spec M T w N r P k X
  have he := mt (ready_iff M T w N r P q k X).mp hx
  change (Branch.cond (ready q) buf
    (putTerm span (curr.natT (hTerm q)) (curr.strT (tTerm q)))).eval M.toLFPInterp
      (args M T w N r P k X) = _
  rw [Branch.cond_no _ _ _ _ _ he,put_spec,hh.evalN,hh.evalS,hTerm,tTerm,
    Compact.height_spec,Compact.replace_spec]
  rfl


theorem base (ht : regular M T w N r) (hs : M.le (M.len T) (M.mul N w)) :
    valid M w N r P q M.zero (put M (M.mul N w) N T) := by
  simp only [valid,h,rows,read_put M _ N N _ (reflN _ _),get_put M _ _ T hs,zeroAdd]
  exact ⟨Register.size M _ _ _ _ (reflN M N),reflN M N,ht,fun _ => reflN M N⟩

theorem preserve (hr : r = Descent.shift M M.zero q) (hp : M.lt M.one P)
    (k : M.Num) (X : M.Str) (hv : valid M w N r P q k X) :
    valid M w N r P q (M.add k M.one) (update M T w N r P q k X) := by
  by_cases hx : done M w N r P q X
  · rw [freeze M T w N r P q k hx]
    exact ⟨hv.1,hv.2.1,hv.2.2.1,fun hn => (hn hx).elim⟩
  let S := rows M w N X
  let m := h M w N X
  let Y := result M S w m r P q
  let a := newN M S w m r P q
  obtain ⟨hd,hg⟩ := Family.step M S w m r P q hr hp hv.2.2.1 hx
  have ha : M.le a N := M.le_trans hd.1 hv.2.1
  have hl : M.le (M.len Y) (M.mul N w) :=
    M.le_trans (Compact.length M _ _ _ _ _) (mulMonoR M ha w)
  have he := active M T w N r P q k hx
  change update M T w N r P q k X = put M (M.mul N w) a Y at he
  rw [he]
  have hh : h M w N (put M (M.mul N w) a Y) = a := read_put M _ _ _ _ ha
  have hy : rows M w N (put M (M.mul N w) a Y) = Y := get_put M _ _ _ hl
  rw [valid,hh,hy]
  refine ⟨Register.size _ _ _ _ _ ha,ha,hg,fun _ => ?_⟩
  rw [succAdd,← M.b4]
  exact M.le_trans (addMono M (reflN M k) ((succ_le M).mpr hd)) (hv.2.2.2 hx)


def state (i : M.Num) := (prog q).value M (data M T w N r P) i

def output (q : ℕ) := (prog q).state height (Sub.lift (fun v => v))

theorem output_spec :
    (output q).eval M.toLFPInterp (data M T w N r P) = state M T w N r P q N := by
  have h : (Sub.lift (fun v => v)).Matches M.toLFPInterp (data M T w N r P)
      (data M T w N r P) := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [output,Loop.state,LFPStrTerm.eval,h.tuple]
  rfl

variable (hr : r = Descent.shift M M.zero q) (hp : M.lt M.one P)
  (ht : regular M T w N r) (hs : M.le (M.len T) (M.mul N w))

include hr hp ht hs in
theorem invariant (i : M.Num) :
    valid M w N r P q i (state M T w N r P q i) := by
  apply (valid_iff M T w N r P q i _).mp
  apply (prog q).verify M (asBounded (ok q)) (data M T w N r P)
  · apply (valid_iff M T w N r P q _ _).mpr
    exact base M T w N r P q ht hs
  · intro k _ X hX
    have hv := preserve M T w N r P q hr hp k X ((valid_iff M T w N r P q k X).mp hX)
    exact ⟨hv.1,(valid_iff M T w N r P q _ _).mpr hv⟩

include hr hp ht hs in
theorem state_succ (i : M.Num) : state M T w N r P q (M.add i M.one) =
    update M T w N r P q i (state M T w N r P q i) := by
  have hv := invariant M T w N r P q hr hp ht hs i
  exact (prog q).transition M _ _ (preserve M T w N r P q hr hp i _ hv).1

theorem noRows (X : M.Str) (hx : h M w N X = M.zero) : done M w N r P q X := by
  apply (clean_links M _ _ _ _ _ _).mpr
  intro j d _ K _ _
  apply M.le_trans (Link.bound _ _ _ _ _ _)
  rw [hx]
  exact M.b9 _

theorem exhausted {a : M.Num} (h : M.le (M.add N a) N) : a = M.zero := by
  apply addCancelL M (a := N)
  rw [M.b3]
  exact M.b7 _ _ h (M.b8 _ _)

include hr hp ht hs in
/-- A term producing a well-formed final family with every fixed layer
under its link bound. No promise about the intermediate tables is assumed. -/
theorem complete :
    let X := (output q).eval M.toLFPInterp (data M T w N r P)
    let m := h M w N X
    let S := rows M w N X
    M.le m N ∧ regular M S w m r ∧ links M S w m r P q := by
  rw [output_spec]
  have hv := invariant M T w N r P q hr hp ht hs N
  refine ⟨hv.2.1,hv.2.2.1,(clean_links M _ _ _ _ _ _).mp ?_⟩
  by_contra hbad
  exact hbad (noRows M w N r P q _ (exhausted M N (hv.2.2.2 hbad)))

end Reduce

end Internal
end FeasibleLowerBounds
