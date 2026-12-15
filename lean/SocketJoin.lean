import SocketSelection
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
theorem lookupRecords (p : Constants) (addr : Bus) (j i : Nat) (ys : List Nat) :
    (lookupLog p j addr ys i).gates =
      (selectionLog j ys i).gates ++ (recordsP (pins p addr j i ys) j ++ []) := rfl

theorem lookupShape (p : Constants) (addr : Bus) (j i : Nat) (ys : List Nat) :
    let a := pins p addr j i ys
    let z := Gen.lookup p j addr ys i
    z.next = a.i+j ∧ z.value.reverse = (planP a j).value :=
  ⟨portsNext _ _ _ _ _ _,Job.sameBus _⟩

def lookupCode := Roster.selectCode ;; portsCode
def beforeLookup (g : Bits) (i j : Nat) (ys : List Nat) (addr : Bus) (r : Bank) :=
  Canopy.entry g i j (Roster.blank (Mask.table ys::Trial.pack addr []::r))
def afterLookup (p : Constants) (g : Bits) (i j : Nat) (ys : List Nat) (addr : Bus)
    (r : Bank) :=
  let z := Gen.lookup p j addr ys i
  finished (tape (lookupLog p j addr ys i).gates g) z.next (Trial.pack z.value.reverse [])
    (Canopy.saved j i) (ticks (2^j)) (Mask.table ys) (Mask.table ys)
    (Trial.pack (addr.drop j) []) r

theorem lookupOk {d j i : Nat} {ys : List Nat} (p : Constants) (addr : Bus)
    (h : FitsAll i j d ys) (u : Ready (pins p addr j i ys) j d)
    (g : Bits) (r : Bank) :
    Good d lookupCode (beforeLookup g i j ys addr r) (afterLookup p g i j ys addr r) := by
  have b := assemble h g (Trial.pack addr []::r)
  have len : (names j i).value.length = 2^j := (leafNames j i).len
  have a := portsRun u (tape (selectionLog j ys i).gates g) (Canopy.saved j i)
    (ticks (2^j)) (Mask.table ys) (Mask.table ys) r
  have t := lookupShape p addr j i ys
  dsimp only at t
  unfold afterLookup
  dsimp only
  rw [t.left,t.right,lookupRecords,Start.nilEnd,tapeJoin]
  rw [← len] at a ⊢
  exact b.next a
#print axioms lookupRecords
#print axioms lookupShape
#print axioms lookupOk
end SatReview.Gen.Hist.VM.Socket
