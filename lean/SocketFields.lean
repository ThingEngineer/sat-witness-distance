import SocketBound
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def packet {n : Nat} (f : CNF n) (L : Nat) (g : Bits) (i : Nat)
    (ys : List Nat) (addr : Bus) (r : Bank) :=
  arena (beforeLookup g i (height f L) ys addr (putCNF f []::r))

def bytes {n : Nat} (f : CNF n) (L : Nat) (g : Bits) (i : Nat)
    (ys : List Nat) (addr : Bus) (r : Bank) :=
  (VM.pack (packet f L g i ys addr r)).length

theorem given {n : Nat} (f : CNF n) (L : Nat) (g : Bits) (i : Nat)
    (ys : List Nat) (addr : Bus) (r : Bank) :
    let s := bytes f L g i ys addr r
    g.length ≤ s ∧ (Mask.table ys).length ≤ s ∧
      (Trial.pack addr []).length ≤ s ∧ (putCNF f []).length ≤ s := by
  let t := putCNF f []::r
  let u := Trial.pack addr []::t
  let z := Mask.table ys::u
  let p := evenKey i::[]::[]::[]::[]::[]::[]::[]::ticks (height f L)::[]::Roster.blank []
  have a : (VM.pack z).length ≤ bytes f L g i ys addr r := packedTail (arena (g::p)) _
  have b := Nat.le_trans (frameFits (Mask.table ys) u).right a
  exact ⟨Nat.le_trans (frameFits g (p++z)).left (packedTail [[],[],[],[]] _),
    Nat.le_trans (frameFits _ u).left a,Nat.le_trans (frameFits _ t).left b,
    Nat.le_trans (frameFits (putCNF f []) r).left (Nat.le_trans (frameFits _ t).right b)⟩
#print axioms given
end SatReview.Gen.Hist.VM.Socket
