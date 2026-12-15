import LedgerStore
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def scan := Read ;; Ledger.program ;; store
def tag (x : Wire) (es : Entries) (v : Bool) (u : Bits) :=
  true::x.plain::Ledger.find (digitsOf x) v es::u
def pending : Bus → Bits → Bits
  | [],t => t
  | x::xs,t => Ledger.pending xs (token (digitsOf x) t)
def render (es : Entries) (v : Bool) : Bus → Bits → Bits
  | [],t => t
  | x::xs,t => tag x es v (Ledger.render es v xs t)
def home (t w u : Bits) (r : Bank) : Bank := []::[]::[]::[]::[]::[]::t::w::u::r
theorem scanOk {d : Nat} (x : Wire) (es : Entries) (v : Bool) (w u : Bits) (r : Bank)
    (a : (digitsOf x).length ≤ d) (l : (Ledger.tape es).length ≤ d) (p : 1 ≤ d) :
    Good d Ledger.scan (Ledger.output (Ledger.tape es) (packetWord (digitsOf x) w) u ([v]::r))
      (Ledger.output (Ledger.tape es) w (tag x es v u) ([v]::r)) := by
  let t := Ledger.tape es
  let k := digitsOf x
  have g := storeOk k t w u (Ledger.find k v es) ([v]::r) a
  rw [plain] at g
  exact (ReadOk t k w u [v] r a p).next
    ((lookupOk k es v ([]::w::u::[v]::r) a l).next g)
theorem sizes {d : Nat} (x : Wire) (xs : Bus) (h : (ownerBits (x::xs)).length ≤ d) :
    (digitsOf x).length ≤ d ∧ (ownerBits xs).length ≤ d :=
  Matrix.divide _ _ (Nat.le_of_succ_le h)
#print axioms scanOk
#print axioms sizes
end SatReview.Gen.Hist.VM.Ledger
