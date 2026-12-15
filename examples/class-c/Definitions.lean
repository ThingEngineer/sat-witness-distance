namespace SatReview
def bit (b : Bool) : Nat := if b then 1 else 0
def xor2 (x y : Bool) := (x && !y) || (!x && y)
def restrict (N : Nat) (a : Nat → Bool) : Fin N → Bool := fun i => a i.val

def extend (N : Nat) (w : Fin N → Bool) : Nat → Bool :=
  fun i => if h : i < N then w ⟨i,h⟩ else false
end SatReview

namespace SatReview
abbrev Word (n : Nat) := Fin n → Bool
structure Lit (n : Nat) where
  idx : Fin n
  sign : Bool
abbrev Clause (n : Nat) := List (Lit n)
abbrev CNF (n : Nat) := List (Clause n)
variable {n : Nat}

def Width (g : CNF n) : Prop := ∀ c, c ∈ g → c.length ≤ 3

def clauseEval (a : Nat → Bool) : Clause n → Bool
  | [] => false
  | l :: ls => (a l.idx.val == l.sign) || clauseEval a ls

def eval (a : Nat → Bool) : CNF n → Bool
  | [] => true
  | c :: cs => clauseEval a c && eval a cs

def Accept (g : CNF n) (a : Nat → Bool) := eval a g = true
def Sat (g : CNF n) (w : Word n) := Accept g (extend n w)
def Has (g : CNF n) := ∃ w, Sat g w
def Unique (g : CNF n) :=
  ∃ w, Sat g w ∧ ∀ v, Sat g v → ∀ i, w i = v i
def dist (a b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => dist a b k + bit (xor2 (a k) (b k))

def ham (z w : Word n) := dist (extend n z) (extend n w) n
def Half (n d : Nat) : Prop := d+d ≤ n
abbrev Radius := Nat → Nat → Prop
def Close (r : Radius) (g : CNF n) (z : Word n) :=
  ∃ w, Sat g w ∧ r n (ham z w)
end SatReview

namespace SatReview
abbrev Bits := List Bool
variable {n : Nat} {α : Type}

def unary : Nat → Bits → Bits
  | 0, t => false :: t
  | k+1, t => true :: unary k t

def putLit (l : Lit n) (t : Bits) := unary l.idx.val (l.sign :: t)
def putList (put : α → Bits → Bits) : List α → Bits → Bits
  | [], t => false :: t
  | x :: xs, t => true :: put x (putList put xs t)

def putCNF (g : CNF n) (t : Bits) :=
  unary n (putList (putList putLit) g t)
end SatReview

namespace SatReview
variable {n : Nat}

def Triple (c : Clause n) : Prop :=
  ∃ l m r, c = [l,m,r] ∧ l.idx ≠ m.idx ∧ l.idx ≠ r.idx ∧ m.idx ≠ r.idx

def SameSigned (c d : Clause n) := ∀ l, l ∈ c ↔ l ∈ d
def Uses (i : Fin n) (c : Clause n) : Prop := ∃ l, l ∈ c ∧ l.idx = i
def Shows (g : CNF n) (i : Fin n) (b : Bool) := ∃ c, c ∈ g ∧ Lit.mk i b ∈ c

def containsVar (i : Fin n) : Clause n → Bool
  | [] => false
  | l :: ls => (l.idx.val == i.val) || containsVar i ls

def degree (i : Fin n) : CNF n → Nat
  | [] => 0
  | c :: cs => bit (containsVar i c) + degree i cs

-- Each clause occurrence has its own vertex, even after deletion.
abbrev Vertex (g : CNF n) := Sum (Fin n) (Fin g.length)
def Live (g : CNF n) (drop : Option (Fin n)) : Vertex g → Prop
  | .inl i => drop ≠ some i
  | .inr _ => True

def Edge (g : CNF n) : Vertex g → Vertex g → Prop
  | .inl i, .inr j => Uses i (g.get j)
  | .inr j, .inl i => Uses i (g.get j)
  | _, _ => False

inductive Walk (g : CNF n) (drop : Option (Fin n)) (x : Vertex g) : Vertex g → Prop
  | start : Live g drop x → Walk g drop x x
  | step {y z} : Walk g drop x y → Edge g y z → Live g drop z → Walk g drop x z

def Connected (g : CNF n) (drop : Option (Fin n)) :=
  ∀ x y, Live g drop x → Live g drop y → Walk g drop x y

structure ClassC (g : CNF n) : Prop where
  odd : ∃ k, n = k+k+1
  triples : ∀ c, c ∈ g → Triple c
  distinct : ∀ i j, SameSigned (g.get i) (g.get j) → i = j
  signs : ∀ i b, Shows g i b
  occ : ∀ i, 3 ≤ degree i g ∧ degree i g ≤ 7
  full : Connected g none
  deletion : ∀ i, Connected g (some i)
end SatReview

namespace SatReview
def Tally : Nat → (Bits → Prop) → Nat → Prop
  | 0, E, k => (E [] ∧ k = 1) ∨ (¬ E [] ∧ k = 0)
  | t+1, E, k => ∃ a b, Tally t (fun u => E (false :: u)) a ∧
                         Tally t (fun u => E (true :: u)) b ∧ k = a+b

def tapes : Nat → Nat
  | 0 => 1
  | t+1 => tapes t + tapes t

theorem tapeCard (t : Nat) : tapes t = 2^t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [tapes, ih, Nat.pow_succ, Nat.mul_succ, Nat.mul_one]
def AtLeast (u v t : Nat) (E : Bits → Prop) : Prop :=
  ∃ k, Tally t E k ∧ u * tapes t ≤ v * k
end SatReview

namespace SatReview
structure Clock where
  factor : Nat
  power : Nat

def Clock.bound (c : Clock) (size : Nat) := c.factor * (size+1)^c.power
abbrev Language := Bits → Prop
abbrev Domain := (n : Nat) → CNF n → Prop
def ordinary3 : Domain := fun _ g => Width g
def restricted3 : Domain := fun _ g => ClassC g
def uniqueOn (D : Domain) : Domain := fun n g => D n g ∧ Unique g
end SatReview

namespace SatReview
def Risk (d t : Nat) (E : Bits → Prop) :=
  ∃ k f, Tally t E k ∧ k+f = tapes t ∧ d*f ≤ tapes t
end SatReview

namespace SatReview.Gen.Hist
theorem powPos (n : Nat) : 0 < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
end SatReview.Gen.Hist

namespace SatReview.Gen.Hist.VM
def readBit (w : Bits) (i : Nat) := (w.get? i).getD false
end SatReview.Gen.Hist.VM

namespace SatReview.Gen.Hist.VM.SelfReduce
def word (n : Nat) (x : Bits) : Word n := restrict n (readBit x)
end SatReview.Gen.Hist.VM.SelfReduce

namespace SatReview.Gen.Hist.VM.TapeTM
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
end SatReview.Gen.Hist.VM.TapeTM

namespace SatReview.Gen.Hist.VM.TapeTM
def acceptsTM (m : Machine) (x b : Bits) := (result m x b).fst = true
def poly (L : Language) := ∃ m, ∀ x, L x ↔ acceptsTM m x []
def verifier (L : Language) := ∃ (m : Machine) (c : Clock), ∀ x, L x ↔
  ∃ w : Bits, w.length ≤ c.bound x.length ∧ acceptsTM m (unary x.length (x++w)) []
def random (L : Language) := ∃ m : Machine, ∀ x,
  (L x → AtLeast 1 2 (m.clock.bound x.length) (acceptsTM m x)) ∧
  (∀ b : Bits, b.length = m.clock.bound x.length → acceptsTM m x b → L x)
end SatReview.Gen.Hist.VM.TapeTM

namespace SatReview.Gen.Hist.VM.TMCall
def sameP := ∀ L, TapeTM.poly L ↔ TapeTM.verifier L
def sameRP := ∀ L, TapeTM.random L ↔ TapeTM.verifier L
end SatReview.Gen.Hist.VM.TMCall

namespace SatReview.Gen.Hist.VM.OutputLaw
abbrev Response := Bits → Bits
end SatReview.Gen.Hist.VM.OutputLaw

namespace SatReview.Gen.Hist.VM.Measure
open OutputLaw
structure Experiment where
  slots : Nat
  reply : Response
def tape (m : TapeTM.Machine) (x : Bits) : Experiment :=
  ⟨m.clock.bound x.length,fun b => (TapeTM.result m x b).snd⟩
end SatReview.Gen.Hist.VM.Measure

namespace SatReview.Gen.Hist.VM.Cuts
structure Ratio where
  num : Nat
  den : Nat
  pos : 0 < den

def lt (x y : Ratio) := x.num*y.den < y.num*x.den
def le (x y : Ratio) := x.num*y.den ≤ y.num*x.den
def half : Ratio := ⟨1,2,by decide⟩
def one : Ratio := ⟨1,1,by decide⟩
def zero : Ratio := ⟨0,1,by decide⟩
end SatReview.Gen.Hist.VM.Cuts

namespace SatReview.Gen.Hist.VM.Cuts
structure Positive where
  lower : Ratio → Prop
  positive : lower zero
  bounded : ∃ q, ¬lower q
  down : ∀ {x y}, le x y → lower y → lower x
  rounded : ∀ {x}, lower x → ∃ y, lt x y ∧ lower y
def below (x : Positive) (q : Ratio) := ∃ r, ¬x.lower r ∧ lt r q
end SatReview.Gen.Hist.VM.Cuts

namespace SatReview.Gen.Hist.VM.Cuts
def rootBound (n : Nat) (y r : Ratio) :=
  y.num^r.den ≤ y.den^r.den * n^r.num

-- For integer bases at least one, use the infimum of rational upper powers.
-- At base zero every upper exponent of a positive cut is positive.
def powerBound (n : Nat) (y : Ratio) (x : Positive) :=
  ∀ r : Ratio, ¬x.lower r → rootBound n y r
def excess (n d : Nat) : Ratio := ⟨d+d-n,2,by decide⟩
def radius (x : Positive) (n d : Nat) := Half n d ∨ powerBound n (excess n d) x
end SatReview.Gen.Hist.VM.Cuts

namespace SatReview.Gen.Hist.VM.Cuts
def probability (k t : Nat) : Ratio := ⟨k,tapes t,by rw [tapeCard]; exact powPos _⟩
def meets (x : Positive) (t : Nat) (E : Bits → Prop) :=
  ∃ k, Tally t E k ∧ ¬x.lower (probability k t)
end SatReview.Gen.Hist.VM.Cuts

namespace SatReview.Gen.Hist.VM.Resize
open Measure
def Exact (j : Nat) (b : Experiment) :=
  (b.reply []).length = j ∧ ∀ t : Bits, t.length = b.slots → (b.reply t).length = j

variable {n : Nat} {a b : Experiment}
def near (r : Radius) (g : CNF n) (x : Bits) := Close r g (SelfReduce.word n x)
end SatReview.Gen.Hist.VM.Resize

namespace SatReview.Gen.Hist.VM.Eventual
def triples : Domain := fun _ g => ∀ c, c ∈ g → Triple c
def exactly : Domain := fun _ g => ∀ c, c ∈ g → c.length = 3
end SatReview.Gen.Hist.VM.Eventual

namespace SatReview.Gen.Hist.VM.Standard
open TapeTM
open Measure
open Resize
def input (pair : Bool) {n : Nat} (g : CNF n) :=
  if pair then unary n (putCNF g []) else putCNF g []
def fixedLength (m : TapeTM.Machine) :=
  ∀ j x, ((tape m (unary j x)).reply []).length = j
def total (m : TapeTM.Machine) :=
  ∀ j x, Exact j (tape m (unary j x))
def problem (pair : Bool) (m : TapeTM.Machine) {n : Nat} (g : CNF n) :=
  tape m (Standard.input pair g)
end SatReview.Gen.Hist.VM.Standard

namespace SatReview.Gen.Hist.VM.Standard
open TapeTM
open Measure
open Resize
def deterministic (pair : Bool) (D : Domain) (r : Radius) :=
  ∃ m : TapeTM.Machine, fixedLength m ∧ ∀ n g, D n g → Has g →
    Resize.near r g ((problem pair m g).reply [])
def randomized (pair : Bool) (D : Domain) (p : Cuts.Positive) :=
  ∃ m : TapeTM.Machine, Standard.total m ∧ ∀ n g, D n g → Has g →
    Cuts.meets p (problem pair m g).slots (fun b => Resize.near Half g ((problem pair m g).reply b))
def late (pair : Bool) (D : Domain) (p : Cuts.Positive) :=
  ∃ (m : TapeTM.Machine) (L : Nat), Standard.total m ∧ ∀ n g, L ≤ n → D n g → Has g →
    Cuts.meets p (problem pair m g).slots (fun b => Resize.near Half g ((problem pair m g).reply b))
def high (pair : Bool) (D : Domain) :=
  ∃ m : TapeTM.Machine, Standard.total m ∧ ∀ d : Nat, 0 < d → ∃ L : Nat,
    ∀ n g, L ≤ n → D n g → Has g → Risk d (problem pair m g).slots
      (fun b => Resize.near Half g ((problem pair m g).reply b))
def exponential (pair : Bool) (D : Domain) :=
  ∃ m : TapeTM.Machine, Standard.total m ∧ ∀ n g, D n g → Has g →
    Risk (2^n) (problem pair m g).slots (fun b => Resize.near Half g ((problem pair m g).reply b))
end SatReview.Gen.Hist.VM.Standard

