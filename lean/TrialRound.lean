import TrialQuotientBit
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def shiftJob (e i b n : Nat) (x : Wire) (rem : Bus) : Job :=
  ⟨e,i,x::rem.take n,b,true⟩

theorem shiftWidth {n : Nat} (e i b : Nat) (x : Wire) (rem : Bus) (l : rem.length = n+1) :
    (shiftJob e i b n x rem).w = n+1 :=
  congrArg Nat.succ (takeSize rem n (Nat.le_of_succ_le (Nat.le_of_eq l.symm)))

def startRound (e i b n : Nat) (rem : Bus) (g q xs : Bits) (r : Bank) :=
  cellsLike g (valKey i) (valKey (e+1)) (valKey (e+2)) (Forge.binary b)
    (pack rem.reverse []) [] ++
    (markers n (false::markers (n+1) [false])::passes (n+1)::q::xs::r)
def finishRound (e i : Nat) (rem : Bus) (g q xs : Bits) (r : Bank) :=
  cellsLike g (valKey i) (valKey (e+1)) (valKey (e+2)) []
    (pack rem.reverse []) [] ++ ([]::[]::q::xs::r)

def prepare := cut ;; Insert
theorem prepareOk {d n e : Nat} (i b : Nat) (x : Wire) (rem : Bus)
    (l : rem.length = n+1) (k : n ≤ d) (he : K (e+2) ≤ d) (hr : Ready d rem)
    (hx : Fits d x) (g q xs : Bits) (r : Bank) :
    Good d prepare (startRound e i b n rem g q (packetWord (digitsOf x) xs) r)
      ((shiftJob e i b n x rem).beginWord g (q::xs::r)) := by
  let t := markers (n+1) [false]
  let z := valKey (e+1)
  let o := valKey (e+2)
  have a := cutOk rem hr l k g (valKey i) z o (Forge.binary b) t
    (passes (n+1)::q::packetWord (digitsOf x) xs::r)
  have u := InsertOk x g (valKey i) z o (Forge.binary b) (pack (rem.take n) [])
    t (passes (n+1)) q xs r hx.right (keyShort he)
  rw [Job.beginWord,Job.entry,shiftWidth e i b x rem l]
  exact a.next u
#print axioms shiftWidth
#print axioms prepareOk
end SatReview.Gen.Hist.VM.Trial
