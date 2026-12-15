import EventualExact
namespace SatReview.Gen.Hist.VM.TapeTM
open Names Iso Aff
-- Two independent doubly infinite tapes over blank, zero, one.
-- Nearest cells first. The right list starts at the head. Empty tails are blank.
abbrev Symbol := Option Bool
abbrev Cells := List Symbol
structure Tape where
  past : Cells
  here : Cells
def scan : Cells → Symbol
  | [] => none
  | a::_ => a
def rest : Cells → Cells
  | [] => []
  | _::s => s
def readout : Cells → Bits
  | [] => []
  | none::_ => []
  | some v::t => v::readout t

-- Left moves preserve the old cell. A write followed by a left move
-- is expressible in two instructions. A stay can also write.
inductive Edit where
  | left
  | stay (c : Symbol)
  | right (c : Symbol)

def edit (t : Tape) : Edit → Tape
  | .left => ⟨rest t.past,scan t.past::t.here⟩
  | .stay v => ⟨t.past,v::rest t.here⟩
  | .right v => ⟨v::t.past,rest t.here⟩

abbrev Action := Edit × Nat
inductive Cmd where
  | inspect (side : Bool) (blank zero one : Action)
  | toss (zero one : Nat)
  | halt (accept : Bool)

def select (e z o : Action) : Symbol → Action
  | none => e
  | some false => z
  | some true => o

structure Snapshot where
  pc : Nat
  a : Tape
  b : Tape

def act (side : Bool) (s : Snapshot) (u : Action) : Snapshot :=
  if side then ⟨u.snd,s.a,edit s.b u.fst⟩ else ⟨u.snd,edit s.a u.fst,s.b⟩

def step (s : Snapshot) (v : Bool) : Cmd → Snapshot
  | .inspect side e z o =>
    act side s (select e z o (scan (if side then s.b else s.a).here))
  | .toss z o => ⟨if v then o else z,s.a,s.b⟩
  | .halt _ => s

abbrev Table := List Cmd
structure Machine where
  table : Table
  clock : Clock

def compute (p : Table) : Nat → Snapshot → Bits → Bool × Bits
  | 0,_,_ => (false,[])
  | t+1,s,b =>
    match p.get? s.pc with
    | none => (false,[])
    | some (.halt v) => (v,readout s.a.here)
    | some cmd => compute p t (step s (readBit b 0) cmd) (b.drop 1)
def plain (x : Bits) : Tape := ⟨[],x.map some⟩
def start (x : Bits) : Snapshot := ⟨0,plain x,plain []⟩
def result (m : Machine) (x b : Bits) :=
  compute m.table (m.clock.bound x.length) (start x) b
theorem plainRead (x : Bits) : readout (plain x).here = x := by
  induction x with
  | nil => rfl
  | cons v x ih => exact congrArg (List.cons v) ih
#print axioms plainRead
end SatReview.Gen.Hist.VM.TapeTM
