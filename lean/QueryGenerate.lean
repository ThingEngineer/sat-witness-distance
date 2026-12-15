import QuerySource
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Flat stream of (zero-based position, polarity) pairs. Position i is
-- encoded as i zeroes followed by a one. No packet delimiters are stored.
def field (i : Nat) (v : Bool) (tail : Bits) := ticks i (true::v::tail)
def fields {n : Nat} : Clause n → Bits → Bits
  | [],z => z
  | x::xs,z => field x.idx.val x.sign (fields xs z)
def stream {n : Nat} : CNF n → Bits
  | [] => []
  | c::g => fields c (stream g)

structure RowsIn where
  positions : Nat
  triples : Nat
  data : Bits

def rowsOf {n : Nat} (g : CNF n) : RowsIn := ⟨n,g.length,stream g⟩
def generate (d : Input) :=
  let a := Gen.compile d 1
  let os := slots a.rows (spares a.value)
  let clauses := external os.length a.rows 0 (fit a.rows a.value) ++ allCycles os
  rowsOf (keepLast clauses)

def fromPacket (q : Chance) (y : Bits) (x : HistoryState) : Option RowsIn :=
  match parse y with
  | none => none
  | some f => some (generate (atStage (instanceAt q f.cnf) x))

theorem generated (d : Input) : generate d = rowsOf (classQuery d) := rfl

theorem fromExact {n : Nat} (g : CNF (n+1)) (h : Width g) (q : Chance) (x : HistoryState) :
    fromPacket q (putCNF g []) x = some (rowsOf (classQuery (atStage (instanceAt q g) x))) := by
  rw [fromPacket,parseExact g h]
  rfl
#print axioms generated
#print axioms fromExact
end SatReview.Gen.Hist.VM.Query
