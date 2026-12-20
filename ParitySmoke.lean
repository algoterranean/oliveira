import FeasibleLowerBounds.ParityNormalize
open FeasibleLowerBounds FeasibleLowerBounds.Parity
namespace ParitySmoke
open Signed DAG

-- All nine consistent terms over two variables, hence 512 families.
def tiny : Family := {∅,{0},{1},{2},{3},{0,2},{0,3},{1,2},{1,3}}
#guard tiny.powerset.card == 512
#guard decide (∀ F ∈ tiny.powerset, check 2 2 F (Signed.compress 2 2 F) = true)

-- Genuine link violation. Opposite signs are never disjoint petals.
def singletonSigns : Family := {{0},{1},{3},{4},{5}}
def exampleLog := Signed.compress 1 2 singletonSigns
#guard check 1 2 singletonSigns exampleLog
#guard !exampleLog.steps.isEmpty
#guard !check 1 2 singletonSigns ⟨exampleLog.out,[]⟩
#guard !check 1 2 singletonSigns ⟨exampleLog.out,[⟨∅,{{0},{1}}⟩]⟩
#guard !check 1 2 singletonSigns ⟨∅,exampleLog.steps⟩

-- Keep a signed singleton core. Two successive replacements can be
-- checked without trusting the greedy choice of positions.
def fan : Family := (Finset.range 11).image fun j => ({1,2*j+2} : VSet)
def fanLog := Signed.compress 2 2 fan
#guard check 2 2 fan fanLog
#guard fanLog.steps.length == 2
#guard decide (({1} : VSet) ∈ fanLog.out)
#guard !decide ((∅ : VSet) ∈ fanLog.out)

def U := Finset.range 4
#guard Blocks.free U 2 2 [{0,2}] == ({1,2} : VSet)
-- On the small examples below we check returned bits directly. These
-- sizes do not meet the asymptotic hypotheses.
def z := List.replicate 16 false
def shared : DAG := ⟨[.neg 0,.any {0,18},.all {0,19},.any {19,20}],21⟩
#guard decide (shared.Valid 16 4)
#guard !decide (shared.Valid 16 3)
#guard !decide ((DAG.mk [.any {18}] 18).Valid 16 2)
#guard parityRefuter 2 1 z ⟨[.any {18}],18⟩ == z
#guard parityRefuter 4 1 z shared == z
#guard parityRefuter 1 1 z ⟨[.all ∅],18⟩ == z
#guard weight 16 (read (parityRefuter 1 1 z ⟨[.any ∅],18⟩)) == 1
#guard weight 16 (read (modRefuter 1 1 3 z ⟨[.all ∅],18⟩)) == 1

-- A genuine compression, independent of greedy ordering. All four
-- petals are positive. The retained variables miss all nine inputs.
def wide : DAG := ⟨[.any (Finset.range 9)],18⟩
def certRow : Frame :=
  ⟨[⟨{∅,{9},{11},{13},{15},{17}},[⟨∅,{{1},{3},{5},{7}}⟩]⟩],
    {9,10,11,12},List.replicate 16 true⟩
def saved : List Bool := (List.range 16).map fun i => decide (i ∉ certRow.keep)
#guard Trace.verify wide 16 1 1 1 2 true [certRow] saved
#guard !Trace.verify wide 16 1 1 1 2 true [{certRow with bits := z}] saved
#guard !Trace.verify wide 16 1 1 1 2 true [certRow] z
#guard !Trace.verify wide 16 1 1 1 2 true [] saved
#guard !Trace.verify wide 16 1 1 1 2 true [{certRow with logs := []}] saved

-- Generator and checker agree across two layers with a shared gate.
def two : DAG := ⟨[.any ∅,.all {18},.any {18,16}],20⟩
def trail := Trace.emit two 16 1 1 2
#guard Trace.verify two 16 1 1 2 2 true trail (true :: z.tail)
#guard !Trace.verify two 16 1 1 2 2 true trail.reverse (true :: z.tail)

-- Full binary verification and strict rejection of extra or missing bits.
namespace Encoded
open FeasibleLowerBounds.Parity.Binary
def c := Codec.circuit.put wide
def t := Codec.trace.put ⟨[certRow],saved⟩
#guard Binary.check 16 1 1 1 2 true c t
#guard !Binary.check 16 1 1 1 2 true c (t ++ [true])
#guard !Binary.check 16 1 1 1 2 true (c.dropLast) t
#guard !Binary.check 16 1 1 1 2 true c (t.dropLast)
#guard construct 1 1 2 true z [] == (z,[])
#guard construct 1 1 2 true z (c ++ [true]) == (z,[])
end Encoded
-- Four consecutive negations of input zero, followed by an OR.
def chain : DAG := ⟨[.neg 0,.neg 18,.neg 19,.neg 20,.any {21,16}],22⟩
#guard !decide (chain.Valid 16 3)
#guard decide ((chain.normalize 16).Valid 16 3)
#guard (chain.normalize 16).gates.length == chain.gates.length
#guard decide (∀ x ∈ [z,true :: z.tail],
  chain.eval 16 (read x) = (chain.normalize 16).eval 16 (read x))
#guard (Binary.acRefuter 1 1 2 true z (Binary.Codec.circuit.put chain)).1.length == 16

end ParitySmoke
