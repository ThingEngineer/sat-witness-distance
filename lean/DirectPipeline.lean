import DirectLink
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
def pipeline (L : Nat) (V : Listing) :=
  connect generator (finish (Selector.dispatch L code V))

def pipelineClock (c : Clock) (L : Nat) :=
  (joinedBudget (finishBudget c (linkedClock c L)).clock).clock

theorem connected {c : Clock} {L : Nat} {x a b : Bits} {j : Nat} (V : Listing) (k : Nat)
    (l : j ≤ leading x) (h : a.length ≤ lengthFor x j) (t : b.length ≤ c.bound x.length)
    (u : Selector.choose L (Aff.assembled x a (j+1)) = false) :
    Route (pipeline L V) (sliced 0 x a b j (zeros (k+5))) ((pipelineClock c L).bound x.length)
      (trialReturn (pipeline L V) (k+6) j x
        (Aff.projection (leading x) (recover (Aff.assembled x a (j+1)) b))) := by
  have s := (queryBounds l h).left
  have g := dispatchDirect (c:=c) V k u l s t
  have p := projectRoute (c:=c) (d:=linkedClock c L) (k:=k+5) l s t g
  have r := packetJoin (r:=zeros (k+5)) (generatorTimed x a b j (zeros (k+2)) l h) p
  exact r.weaken ((joinedBudget (finishBudget c (linkedClock c L)).clock).covers _)

-- The recovery is exactly the one used in the isolation proof, for any
-- putative approximation program and any recovery coins. Only the hash
-- has been supplied. No unspent tape is spent on searching.
theorem pipelineExact {n : Nat} (g : CNF n) (w : Width g) (q : Chance) (m : Program)
    (V : Listing) (k j : Nat) (a b z : Bits) (c : Clock)
    (l : j ≤ n) (h : a.length ≤ hashBits n (j+1)) (t : b.length ≤ c.bound (putCNF g []).length)
    (d : ¬ fitsAddress q (encode g (j+1) a)) :
    let P := pipeline (Walsh.sideLength q) V
    let x := putCNF g []
    Route P (sliced 0 x a b j (zeros (k+5))) ((pipelineClock c (Walsh.sideLength q)).bound x.length)
      (trialReturn P (k+6) j x (asReply b (recoverOn q m g (j+1) a z))) := by
  have i : leading (putCNF g []) = n := leadingUnary _ _
  have s : a.length ≤ lengthFor (putCNF g []) j := by rw [lengthFor,i,← hashLength]; exact h
  have r := directLaw q m (encode g (j+1) a) d
  have y := connected (c:=c) (L:=Walsh.sideLength q) V k (by rw [i]; exact l) s t
    (by rw [assembledExact]; exact r.left)
  rw [assembledExact,i,recoverExact _ (encodeWidth w _ _),← r.right.right.left z] at y
  dsimp only
  rw [← answerExact]
  exact y
#print axioms connected
#print axioms pipelineExact
end SatReview.Gen.Hist.VM.Direct
