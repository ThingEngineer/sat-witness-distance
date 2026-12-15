import BusWindow
namespace SatReview.Gen.Hist
open Names
-- A concrete pair of adjacent axis computations and its terminal matrix.
structure PairSite where
  start : Nat
  bus : Signals
  x : Axis
  y : Axis

namespace PairSite
def width (s : PairSite) := bitsUsed s.x + bitsUsed s.y
def leftRun (s : PairSite) := axisRun (s.bus.take (bitsUsed s.x)) s.x s.start
def rightRun (s : PairSite) :=
  axisRun ((s.bus.drop (bitsUsed s.x)).take (bitsUsed s.y)) s.y s.leftRun.next
def output (s : PairSite) := patch s.leftRun.value s.rightRun.value s.rightRun.next
def cell (s : PairSite) (u v : Nat) := s.rightRun.next + (u*s.rightRun.value.length + v)
end PairSite

def exported (d : Input) (xs : Signals) := ∀ k, uses k xs ≠ 0 → terminal d k

structure SiteOK (d : Input) (off : Nat) (s : PairSite) : Prop where
  bus : BusWindow d off s.start s.bus
  enough : s.width ≤ s.bus.length
  shapes : completeAxis s.x ∧ completeAxis s.y
  leftRows : ∀ t, valid (evenScore d t) s.leftRun.rows
  rightRows : ∀ t, valid (evenScore d t) s.rightRun.rows
  cells : ∀ t, valid (evenScore d t) s.output.rows
  outputs : exported d s.output.value

variable {d : Input} {off : Nat} {s : PairSite}

theorem siteGrows (a : SiteOK d off s) :
    s.start ≤ s.leftRun.next ∧ s.leftRun.next ≤ s.rightRun.next ∧ s.rightRun.next ≤ s.output.next := by
  have f := available a.bus.pos false
  have x := axisScope f (taking a.bus.scope (bitsUsed s.x)) s.x
  have y := axisScope (f.up x.grows)
    (raiseScope (taking (dropping a.bus.scope (bitsUsed s.x)) (bitsUsed s.y)) x.grows) s.y
  exact ⟨x.grows,y.grows,(termRun (f.up (Nat.le_trans x.grows y.grows))
    (raiseScope x.out y.grows) y.out).grows⟩

theorem siteTerminal (a : SiteOK d off s) {u v : Nat}
    (hu : u < s.leftRun.value.length) (hv : v < s.rightRun.value.length) :
    terminal d (s.cell u v) := by
  have g := (patchIndex hu hv (a.cells 0)).left
  let j := u*s.rightRun.value.length+v
  have l : j < s.output.value.length := by
    rw [PairSite.output,(patchSize _ _ _).right]
    exact rowMajor hu hv
  have h := outputHit s.output.value j l
  have e : s.output.value.getD j root = aux (s.cell u v) := g
  rw [e] at h
  exact a.outputs _ h

theorem siteIndex (s : PairSite) {k : Nat} (l : s.rightRun.next ≤ k)
    (h : k < s.output.next) :
    ∃ u v, u < s.leftRun.value.length ∧ v < s.rightRun.value.length ∧ k = s.cell u v := by
  rw [PairSite.output,(patchSize _ _ _).left] at h
  cases Nat.le.dest l with
  | intro j eq =>
    rw [← eq] at h
    have r := Rank.cancelLt h
    let n := s.rightRun.value.length
    have p : 0 < n := by
      cases Nat.eq_zero_or_pos n with
      | inr t => exact t
      | inl t =>
        have z : s.rightRun.value.length = 0 := t
        rw [z,Nat.mul_zero] at r
        exact False.elim (Nat.not_lt_zero _ r)
    rw [Nat.mul_comm] at r
    refine ⟨j/n,j%n,earlyQuot p r,Nat.mod_lt _ p,?_⟩
    have w : j/n*n + j%n = j := by rw [Nat.mul_comm,Nat.add_comm,qrDecomp]
    exact eq.symm.trans (congrArg (fun t => s.rightRun.next+t) w.symm)
#print axioms siteGrows
#print axioms siteTerminal
#print axioms siteIndex
end SatReview.Gen.Hist
