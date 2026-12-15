import TrialStore
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def cells (e i : Nat) (c : Wire) (g t u xs ys : Bits) : Bank :=
  [g,valKey i,digitsOf c,[],valKey (e+1),valKey (e+2),[],[],[],[],t,u,xs,ys]

def oneDigit (sub : Bool) := fetch 12 3 ;; Forge.fork 10 pickY ;; keep sub ;; (spill 3 13 ;; wipe 3)

theorem oneDigitOk {d e : Nat} (h : K (e+2) ≤ d) (sub : Bool) (i c v j : Nat)
    (x : Wire) (g u xs ys : Bits) (r : Bank) (hx : Fits d x)
    (hc : K c ≤ d) (hn : K (i+5) ≤ d) :
    Good d (oneDigit sub)
      (cells e i (plain c) g (remaining v j) u (packetWord (digitsOf x) xs) ys ++ r)
      (cells e (i+5) (plain (i+4))
        (tape (fullLog x (flipIf (digitWire e v j) sub) (plain c) i).gates g)
        (remaining v (j+1)) (packetWord (valKey (i+1)) u) xs
        (packetWord (digitsOf x) ys) ++ r) := by
  let z := valKey (e+1)
  let o := valKey (e+2)
  have l := loadX i c x g z o (remaining v j) u xs ys r hx.right
  have a := selectOk h i c x g v j (u::xs::ys::r)
  have t := wireShort h v j
  rw [digitId] at t
  have b := keepOk sub i c (yID e (digit v j)) x g z o (remaining v (j+1))
    u (xs::ys::r) hx.right t (keyShort hc) hn
  rw [raise hx] at b
  have p (k : Nat) : flipIf (plain k) sub = ⟨k,true,!sub⟩ := by cases sub <;> rfl
  rw [digitId,p]
  exact l.next (a.next (b.next (storeX (i+5) (i+4) x _ z o (remaining v (j+1))
    (packetWord (valKey (i+1)) u) xs ys r hx.right)))
#print axioms oneDigitOk
end SatReview.Gen.Hist.VM.Trial
