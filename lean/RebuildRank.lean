import RebuildSigns
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def request (a : Flow.Data) : Bypass.Request :=
  ⟨a.e,(Cross.found a).next,a.m.q*a.m.kept.length,a.m.q*2^a.j,a.x,mixed a⟩
def stash (a : Flow.Data) (r : Bank) := savedB (Roster.ticks a.n) (Roster.ticks a.j) r
def inlet (a : Flow.Data) (g : Bits) (r : Bank) := Bypass.start (request a) (Cross.after a g) (stash a r)

variable {n L : Nat} {a : Flow.Data} {g : Bits} {f : CNF n}
theorem framed (h : Cross.Legal a g f L) : Bypass.Framed (request a) (Cross.after a g) :=
  ⟨(mixedInfo h).right.trans h.frame.exactLength.symm,h.frame.signs,
    (mixedInfo h).left,constantsBound h,Cross.afterBound h.frame⟩

theorem flipRank (h : Cross.Legal a g f L) (r : Bank) :
    Executes flipP (staged a g r) (inlet a g r) := by
  let z := valKey (a.e+1)
  let o := valKey (a.e+2)
  let i := valKey (Cross.found a).next
  let u := Forge.binary (a.m.q*a.m.kept.length)
  let t := Forge.binary (a.m.q*2^a.j)
  let tailB := []::[]::t::Trial.pack (mixed a) []::Roster.ticks (a.n+1)::stash a r
  let d := Flow.mass (staged a g r)
  have v : (Trial.pack a.x.reverse []).length ≤ d := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have w : (Roster.ticks (a.n+1)).length ≤ d := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have k := Nat.le_of_succ_le (Nat.le_trans (Nat.le_of_eq (markersLen (a.n+1) [false]).symm) w)
  have readyX := Bypass.signsReady (xs:=a.x.reverse)
    (fun x hx => h.frame.signs x ((reverseLists _ _).mp hx)) v
  have p := transfers a.x.reverse readyX (Cross.after a g) i z o u [] tailB []
  have len : a.x.reverse.length = a.n+1 := (revLength _ []).trans h.frame.exactLength
  have e : List.reverseAux a.x.reverse [] = a.x := Job.sameBus _
  rw [len,e] at p
  have b : Bypass.widthB (request a) = a.n+1 := h.frame.exactLength
  rw [inlet,Bypass.start,Bypass.spare,b]
  exact Flow.charge (Forge.Walk.exit (cellsLike (Cross.after a g) i z o u [] (Trial.pack a.x []))
    [] tailB p k)
#print axioms framed
#print axioms flipRank
end SatReview.Gen.Hist.VM.Rebuild
