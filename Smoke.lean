import FeasibleLowerBounds.Constructor
open FeasibleLowerBounds

namespace Smoke
def path : Circuit 9 1 :=
  ⟨.push .empty .meet (.edge 0 3 (by decide)) (.edge 3 6 (by decide)),.gate 0⟩

def pathResult := refute 2 (by decide) path

-- {0,3,6} is the discarded union, so the returned triangle uses 7.
#guard pathResult.edge 0 3 && pathResult.edge 3 7 && !pathResult.edge 3 6

def star : (j : ℕ) → j ≤ 29 → Circuit 30 j
  | 0, _ => ⟨.empty,.zero⟩
  | j+1,h =>
    let c := star j (by omega)
    ⟨.push c.net .join c.out (.edge 0 ⟨j+1,by omega⟩ (by simp)),.gate 0⟩

-- The small value of u exercises a real compression and a reserved empty core.
def starResult := select (star 29 le_rfl) 2 3 (by decide)
#guard (List.range 30).any (fun i => starResult.edge 0 i)
#guard (match starResult with | .clique _ => false | .partition _ => true)

-- A circuit that is identically true returns a coloring.
def yes : Circuit 9 0 := ⟨.empty,.one⟩
#guard !(refute 2 (by decide) yes).edge 0 1
open FeasibleLowerBounds.Encoding
def z := List.replicate 9 true
def testWord := write path
#guard mon (z,testWord)
#guard count testWord == 1
#guard mismatch 3 z testWord (output 3 (by decide) z testWord)
#guard !(mon (z,[]))
#guard !(mon (z,cEnc ([],(2,0)))) -- nonexistent gate
#guard !(mon (z,cEnc ([],(3,0)))) -- self-edge
#guard !(mon (z,cEnc ([],(3,9)))) -- out of range
#guard output 3 (by decide) z [] == List.replicate 81 false
-- Check the separately implemented guarded fold on the compressed star.
def starScan := FP.table 2 30 14 (gates (star 29 le_rfl).net)
#guard starScan.1.length == 29
#guard !starScan.2.2.isEmpty
#guard FP.graphBit 2 9 (gates path.net,put path.out) 3 7
#guard !FP.graphBit 2 9 (gates path.net,put path.out) 3 6
#guard !FP.graphBit 2 9 (gates yes.net,put yes.out) 0 1
end Smoke
