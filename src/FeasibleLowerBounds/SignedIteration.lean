module
public import FeasibleLowerBounds.SignedReduction

/-! Bounded compression inside every VPV model. Reuse the clique table registers and exhaustion argument with the signed reduction. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace SignedReduce
open Layer Layers Register Reduce
def hTerm (q : ℕ) :=
  Compact.heightTerm n height table (pick core (layers q)) (pick petals (layers q))

def tTerm (q : ℕ) :=
  Compact.replaceTerm n height table (pick core (layers q)) (pick petals (layers q))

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
      (.and (curr.propT (check q).toOpen)
        (.imp (.not (ready q)) (.leNum (.add (.var .here) heightAt) N))))

variable (M : VPVModel.{u}) (T : M.Str) (w N r P : M.Num) (q : ℕ)

def valid (k : M.Num) (X : M.Str) :=
  M.le (M.len X) (cap M w N) ∧ M.le (h M w N X) N ∧
  regular M (Reduce.rows M w N X) w (h M w N X) q ∧
  (¬done M w N r P q X → M.le (M.add k (h M w N X)) N)

theorem valid_iff (k : M.Num) (X : M.Str) :
    Loop.holds M (asBounded (ok q)) (data M T w N r P) k X ↔ valid M w N r P q k X := by
  apply (Branch.flag_iff M (ok q) (args M T w N r P k X)).trans
  have he := ((curr_spec M T w N r P k X).realize (check q).toOpen).trans
    ((M.realize_toOpen _ _).trans (check_iff M _ _ _ _ _ q))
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
    let S := Reduce.rows M w N X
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

theorem base (ht : regular M T w N q) (hs : M.le (M.len T) (M.mul N w)) :
    valid M w N r P q M.zero (put M (M.mul N w) N T) := by
  simp only [valid,h,Reduce.rows,read_put M _ N N _ (reflN _ _),get_put M _ _ T hs,zeroAdd]
  exact ⟨Register.size M _ _ _ _ (reflN M N),reflN M N,ht,fun _ => reflN M N⟩

theorem preserve (hr : r = M.mul (num M 2) (num M q)) (hp : M.lt M.one P)
    (k : M.Num) (X : M.Str) (hv : valid M w N r P q k X) :
    valid M w N r P q (M.add k M.one) (update M T w N r P q k X) := by
  by_cases hx : done M w N r P q X
  · rw [freeze M T w N r P q k hx]
    exact ⟨hv.1,hv.2.1,hv.2.2.1,fun hn => (hn hx).elim⟩
  let S := Reduce.rows M w N X
  let m := h M w N X
  let Y := result M S w m r P q
  let a := newN M S w m r P q
  obtain ⟨hd,hg⟩ := step M S w m r P q hr hp hv.2.2.1 hx
  have ha : M.le a N := M.le_trans hd.1 hv.2.1
  have hl : M.le (M.len Y) (M.mul N w) :=
    M.le_trans (Compact.length M _ _ _ _ _) (mulMonoR M ha w)
  have he := active M T w N r P q k hx
  change update M T w N r P q k X = put M (M.mul N w) a Y at he
  rw [he]
  have hh : h M w N (put M (M.mul N w) a Y) = a := read_put M _ _ _ _ ha
  have hy : Reduce.rows M w N (put M (M.mul N w) a Y) = Y := get_put M _ _ _ hl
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

variable (hr : r = M.mul (num M 2) (num M q)) (hp : M.lt M.one P)
  (ht : regular M T w N q) (hs : M.le (M.len T) (M.mul N w))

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

include hr hp ht hs in
/-- A term producing a well-formed final family with every fixed layer
under its link bound. No promise about the intermediate tables is assumed. -/
theorem complete :
    let X := (output q).eval M.toLFPInterp (data M T w N r P)
    let m := h M w N X
    let S := Reduce.rows M w N X
    M.le m N ∧ regular M S w m q ∧ links M S w m r P q := by
  rw [output_spec]
  have hv := invariant M T w N r P q hr hp ht hs N
  refine ⟨hv.2.1,hv.2.2.1,(clean_links M _ _ _ _ _ _).mp ?_⟩
  by_contra hbad
  exact hbad (noRows M w N r P q _ (exhausted M N (hv.2.2.2 hbad)))

theorem storage (ha : M.le M.one (M.mul r P))
    (ht : regular M T w N q) (hl : links M T w N r P q) :
    M.le N (M.mul (num M (q+1)) (pow M (M.mul r P) q)) := by
  have he := Count.cover M N (Count.allOnes M N) (List.range (q+1))
    (fun j i => Link.width M T w i = num M j) (pow M (M.mul r P) q)
    (by
      intro j hj
      have hj' : j ≤ q := Nat.le_of_lt_succ (List.mem_range.mp hj)
      exact ⟨layerFlags M T w N j,M.le_trans (layer_bound M T w N r P q hl hj')
        (pow_mono M ha hj'),fun i hi he => (membership _ _ _ _ _ _).mpr ⟨hi,he⟩⟩)
    (by
      intro i hi _
      obtain ⟨j,hj,he⟩ := below M (ht.2 i hi : M.le (Link.width M T w i) (num M q))
      exact ⟨j,List.mem_range.mpr (by omega),he⟩)
  rw [Count.full M N _ (Count.all_bits M N),List.length_range,mulComm] at he
  exact he

end SignedReduce

end FeasibleLowerBounds.Internal.Restriction
