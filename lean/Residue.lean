import Suffix
namespace SatReview.Gen.Hist
open Names
theorem lowDigit (r q t j : Nat) (lt : j < r) :
    digit (2^r*q+t) j = digit t j := by
  induction r generalizing t j with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ r ih =>
    let v := 2^(r+1)*q+t
    have e : 2*(2^r*q+t/2)+t%2 = v := by
      have h := qrDecomp t 2
      rw [Nat.add_comm] at h
      rw [Nat.mul_add,← Rank.reassoc,Nat.add_assoc,h]
      have eq : 2^(r+1) = 2*2^r := by rw [Nat.pow_succ,Nat.mul_comm]
      exact congrArg (fun u => u*q+t) eq.symm
    have g := qrAt (Nat.zero_lt_succ 1) (Nat.mod_lt t (Nat.zero_lt_succ 1)) e
    cases j with
    | zero => exact congrArg (fun u : Nat => u == 1) g.right.symm
    | succ j =>
      have f : v/2 = 2^r*q+t/2 := g.left.symm
      have u : digit v (j+1) = digit (v/2) j := by unfold digit; rw [shiftSplit]
      rw [f,ih _ j (Nat.lt_of_succ_lt_succ lt)] at u
      exact u.trans (by unfold digit; rw [shiftSplit])

theorem modDigit (r x j : Nat) (lt : j < r) :
    digit (x%(2^r)) j = digit x j := by
  have e := lowDigit r (x/2^r) (x%2^r) j lt
  rw [Nat.add_comm,qrDecomp] at e
  exact e.symm

variable {d : Input} {g : CNF d.n} {z : Word (owners d).length} {t : Nat}

-- Only the scoring suffix and low r rank bits are constrained. This is
-- meaningful even for a residue having no surviving satisfying witness.
def predicts (d : Input) (z : Word (owners d).length) (t L : Nat) :=
  ∃ a, preserve (asBit t) a d.r ∧ valid a (back d).rows ∧ reducedLoss d z a = L

theorem predictionExists (o : LayoutOK d) (z : Word (owners d).length) (t : Nat) :
    ∃ L, predicts d z t L := by
  have u := rankScope d
  cases (scoreDet u.right u.left o.axis).existsFor (asBit t) with
  | intro a ha => exact ⟨_,a,keepTo ha.left (Nat.le_trans o.fits (cutBound d)),ha.right,rfl⟩

theorem predictionUnique (o : LayoutOK d) {L M : Nat}
    (p : predicts d z t L) (q : predicts d z t M) : L = M := by
  cases p with
  | intro a ha =>
    cases q with
    | intro b hb =>
      have low : preserve a b d.r :=
        fun j h => (hb.left j h).trans (ha.left j h).symm
      exact ha.right.right.symm.trans
        ((lossLocal o z ha.right.left hb.right.left low).trans hb.right.right)

theorem witnessPrediction (o : LayoutOK d) (z v : Word (owners d).length)
    (h : Sat (formula d) v) :
    predicts d z (rankOf d v % 2^d.r) (reducedLoss d z (decode d v)) := by
  have s := ((recordParts d _).mp (decodeValid d v h)).right
  refine ⟨decode d v,?_,s,rfl⟩
  intro j hj
  exact (rankDigits (decode d v) d.extra j (Nat.lt_of_lt_of_le hj o.fits)).trans
    (modDigit d.r (rankOf d v) j hj).symm

def errorCap (d : Input) := count (owners d) + deviation d.maps.length d.r

theorem residueError (o : LayoutOK d) (v : Word (owners d).length)
    (h : Sat (formula d) v) {L : Nat} (p : predicts d z (rankOf d v % 2^d.r) L) :
    Near (2*ham z v) L (errorCap d) := by
  rw [predictionUnique o p (witnessPrediction o z v h)]
  exact physicalError d z v h

theorem residueSafe (o : LayoutOK d) (v : Word (owners d).length)
    (h : Sat (formula d) v) {L slack : Nat} (p : predicts d z (rankOf d v % 2^d.r) L)
    (margin : (owners d).length + slack + errorCap d < L) :
    (owners d).length + slack < 2*ham z v := by
  cases Nat.lt_or_ge ((owners d).length + slack) (2*ham z v) with
  | inl lt => exact lt
  | inr ge =>
    exact False.elim (Nat.not_le_of_gt margin (Nat.le_trans (residueError o v h p).right
      (Nat.add_le_add_right ge _)))
#print axioms lowDigit
#print axioms modDigit
#print axioms predictionExists
#print axioms predictionUnique
#print axioms witnessPrediction
#print axioms residueError
#print axioms residueSafe
end SatReview.Gen.Hist
