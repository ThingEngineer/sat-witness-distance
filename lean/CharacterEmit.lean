import CharacterShip
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def shiftDown : Forge.Block := ⟨rebase 4 countCode,_,lin 4 3⟩
def home (y a s : Bits) (r : Bank) := []::[]::[]::[]::y::[]::a::s::r
def emit := Start.twin 6 1 ;; Character.code ;; Ship ;; shiftDown
def nextBit (k n : Nat) (as : List Nat) (s : Bits) :=
  true::Matrix.cellBits k (n,Character.row k n as) s
theorem emitOk {d k : Nat} (n : Nat) (as : List Nat) (s : Bits) (r : Bank)
    (l : k ≤ d) (q : (Character.codes k as).length ≤ d) :
    Good d Character.emit (home (Direct.word k n) (Character.codes k as) s r)
      (home (dec (Direct.word k n)) (Character.codes k as) (nextBit k n as s) r) := by
  let y := Direct.word k n
  let a := Character.codes k as
  let w := Character.row k n as
  let z := nextBit k n as s
  have hy : y.length ≤ d := Nat.le_trans (Nat.le_of_eq (serializeLength k (asBit n))) l
  have h := twinOk (i:=5) (j:=0) (F:=fun U V => V::[]::[]::y::[]::U::s::r)
    ⟨fun V => ⟨[V,[],[],y,[]],s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::[]::y::[]::U::s::r,rfl,fun _ => rfl⟩⟩ a [] q
  have m := Nat.le_trans (count k as) q
  have b : w.length ≤ d := Nat.le_trans (Nat.le_of_eq (mapRangeSize as.length
    (fun j => Walsh.character k (Walsh.readCodes as j) n))) m
  have t : Good d shiftDown (home y a z r) (home (dec y) a z r) :=
    ⟨runSafe [[],[],[],[]] (downOk y (a::z::r) hy).sound⟩
  exact h.next ((correct n as ([]::a::s::r) l m).next ((ShipOk w y a s r b hy).next t))
#print axioms emitOk
end SatReview.Gen.Hist.VM.Character
