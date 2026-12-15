import LeastAdd
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def buildStep := Pad ;; Least.code ;; Least.insert
def work (k : Nat) (xs : List Nat) (r : Bank) :=
  desk [] (Character.codes k xs) [] [] (tally k::ones k::Roster.ticks (2^k)::r)
def next (k : Nat) (xs : List Nat) := chosen k xs (2^k)
theorem masterEq (k : Nat) (xs : List Nat) :
    master k xs = true::packetWord (tally k) (Character.codes k xs) := by
  rw [packetWord,zeroWord]
  rfl
theorem buildOk {k d : Nat} (xs : List Nat) (r : Bank) (l : k ≤ d)
    (q : (master k xs).length ≤ d) (p : (Roster.ticks (2^k)).length ≤ d)
    (h : Walsh.triples (xs.length+1) < 2^k) :
    Good d buildStep (Least.work k xs r) (Least.work k (Least.next k xs::xs) r) := by
  let m := Character.codes k xs
  let t := Roster.ticks (2^k)
  let z := tally k
  let o := ones k
  let w := Direct.word k (Least.next k xs)
  have u : z.length ≤ d := Nat.le_trans (Nat.le_of_eq (tallyLen k)) l
  have v := PadOk m z o t r u (Nat.le_trans (Nat.le_of_eq (Direct.fullWord k).left) l) p
  have e := correct xs (z::o::t::r) l q (Character.marks p)
  rw [Least.input,Least.output,masterEq,found xs h] at e
  have b : w.length ≤ d := Nat.le_trans (Nat.le_of_eq (serializeLength _ _)) l
  have a := insertOk z m w (z::o::t::r) u b
  rw [← Triplet.revPacket] at a
  exact v.next (e.next a)
theorem built (k n : Nat) :
    Walsh.buildCodes k (n+1) = Least.next k (Walsh.buildCodes k n)::Walsh.buildCodes k n := by
  rw [Least.next,chosen,Triplet.collisions,Walsh.builtSize]
  rfl
#print axioms masterEq
#print axioms buildOk
#print axioms built
end SatReview.Gen.Hist.VM.Least
