import SocketWalk
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def portsCode := orientCode ;; each 7 putPort

def finished (g : Bits) (i : Nat) (o t c b y w : Bits) (r : Bank) :=
  panel g i [] [] ++ ([]::o::[]::tail t c b y w r)

theorem portsRun {d n : Nat} {a : Pins} (h : Ready a n d)
    (g t c b y : Bits) (r : Bank) :
    Good d portsCode
      (incoming g a.i n a.u a.v t c b y (Trial.pack a.addr []) ++ r)
      (finished (tape (recordsP a n) g) (a.i+n) (Trial.pack (planP a n).value [])
        t c b y (Trial.pack (a.addr.drop n) []) r) := by
  have hi := Nat.le_trans (kMono (Nat.le_add_right _ _)) h.keys
  have u := orientOk a.u a.v h.leftLen h.rightLen h.left h.right hi h.bits
    g t c b y (Trial.pack a.addr []) r
  have v := walkP h n (Nat.le_refl _) g [false] t c b y r
  have p : a.u.drop n = [] := by rw [← h.leftLen]; exact gone _
  have q : a.v.drop n = [] := by rw [← h.rightLen]; exact gone _
  rw [stateP,stateP,p,q] at v
  exact u.next (Forge.Walk.exit (panel (tape (recordsP a n) g) (a.i+n) [] []) []
    (Trial.pack (planP a n).value []::[]::tail t c b y (Trial.pack (a.addr.drop n) []) r)
    v h.bits)
#print axioms portsRun
end SatReview.Gen.Hist.VM.Socket
