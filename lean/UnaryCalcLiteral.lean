import UnaryCalcWriter
namespace SatReview.Gen.Hist.VM.UnaryCalc
open Names Iso Aff Selector Schedule
abbrev Key := Clauses.Key
abbrev Address (k : Args → Key) := Expr (fun a => Numbered.name (k a))
def stream : Clauses.Rows → Bits → Bits
  | [],z => z
  | x::xs,z => true::Numbered.chunk x (stream xs z)
abbrev Prints (rs : Args → Clauses.Rows) :=
  Writer (fun a z => stream (rs a) z)

variable {t i : Args → Nat}
def ctrl (u : Expr t) (v : Expr i) : Address (fun a => .ctrl (t a) (i a)) :=
  u.pair (v.pair (Expr.const 0))
def cellKey (u : Expr t) (d : Bool) (v : Expr i) (b : Tableau.Letter) :
    Address (fun a => .cell (t a) d (i a) b) :=
  u.pair (v.pair (Expr.const (Numbered.tag d b)))

def unaryOut (u : Expr i) : Writer (fun a z => unary (i a) z) :=
  ((marksOut u).cat (bitOut false)).cast (fun _ _ => (Start.countMarks _ _).symm)
def signed (u : Expr i) (v : Bool) : Writer (fun a z => true::unary (i a) (v::z)) :=
  (bitOut true).cat ((unaryOut u).cat (bitOut v))

variable {p q r : Args → Key}
def pin (u : Address p) : Prints (fun a => [.pin (p a)]) :=
  (bitOut true).cat ((signed u true).cat (bitOut false))
def ban (u : Address p) : Prints (fun a => [.ban (p a)]) :=
  (bitOut true).cat ((signed u false).cat (bitOut false))
def imply (u : Address p) (v : Address q) : Prints (fun a => [.imply (p a) (q a)]) :=
  (bitOut true).cat ((signed u false).cat ((signed v true).cat (bitOut false)))
def fire (u : Address p) (v : Address q) (w : Address r) :
    Prints (fun a => [.fire (p a) (q a) (r a)]) :=
  (bitOut true).cat ((signed u false).cat ((signed v false).cat
    ((signed w true).cat (bitOut false))))
def pick (u : Address p) (v : Address q) (w : Address r) :
    Prints (fun a => [.pick (p a) (q a) (r a)]) :=
  (bitOut true).cat ((signed u true).cat ((signed v true).cat
    ((signed w true).cat (bitOut false))))

theorem append (x y : Clauses.Rows) (z : Bits) :
    stream (x++y) z =
      stream x (stream y z) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    exact congrArg (fun u => true::Numbered.chunk a u) ih

def join {x y : Args → Clauses.Rows} (u : Prints x) (v : Prints y) :
    Prints (fun a => x a ++ y a) := (u.cat v).cast (fun _ _ => (append _ _ _).symm)

theorem close (x : Clauses.Rows) (z : Bits) : stream x (false::z) = putList Numbered.chunk x z := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (fun u => true::Numbered.chunk a u) ih
#print axioms append
#print axioms close
end SatReview.Gen.Hist.VM.UnaryCalc
