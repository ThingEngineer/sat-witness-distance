import AffineBranch
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- Stream bits to register 4 in wire order. Its top is the latest bit.
def marksOut : Nat → Bits → Bits
  | 0,y => y
  | k+1,y => marksOut k (true::y)

def unaryOut (i : Nat) (y : Bits) := false::marksOut i y
def litOut (i : Nat) (v : Bool) (y : Bits) := v::unaryOut i (true::y)
def pinOut (i : Nat) (v : Bool) (y : Bits) := false::litOut i v (true::y)
def ruleOut (i p : Nat) (u v w : Bool) (y : Bits) :=
  false::litOut (p+1) (Iso.advance u v w) (litOut p (!w) (litOut i (!v) (true::y)))
def gateOut (i p : Nat) (u : Bool) (y : Bits) :=
  ruleOut i p u true true (ruleOut i p u true false
    (ruleOut i p u false true (ruleOut i p u false false y)))

def body {n : Nat} (g : CNF n) (t : Bits) := putList (putList putLit) g t

theorem unaryReverse (i : Nat) (y t : Bits) :
    rev (unaryOut i y) t = rev y (unary i t) := by
  induction i generalizing y with
  | zero => rfl
  | succ _ ih => exact ih (true::y)

theorem litReverse (i : Nat) (v : Bool) (y t : Bits) :
    rev (litOut i v y) t = rev y (true::unary i (v::t)) :=
  unaryReverse i (true::y) (v::t)

theorem pinReverse {n : Nat} (g : CNF n) (i : Fin n) (v : Bool) (y t : Bits) :
    rev (pinOut i.val v y) (body g t) = rev y (body (pin g i v) t) :=
  litReverse i.val v (true::y) (false::body g t)

theorem ruleReverse (h : Nat) (i : Fin (h+1)) (u v w : Bool) (y t : Bits) :
    rev (ruleOut i.val h u v w y) t =
      rev y (true::putList putLit (rule i (fresh h) u v w) t) := by
  unfold ruleOut
  rw [rev,litReverse,litReverse,litReverse]
  rfl
#print axioms unaryReverse
#print axioms litReverse
#print axioms pinReverse
#print axioms ruleReverse
end SatReview.Gen.Hist.VM.Aff
