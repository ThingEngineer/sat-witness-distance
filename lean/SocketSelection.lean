import SocketRun
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def pins (p : Constants) (addr : Bus) (j i : Nat) (ys : List Nat) : Pins :=
  let a := selection j ys i
  ⟨p,addr,a.value.fst,a.value.snd,a.next⟩

theorem earlySmall {d i : Nat} {xs : Signals} (h : early xs i) (l : K i ≤ d) :
    small d xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    have hi := Nat.le_trans (kMono (Nat.le_of_lt (h x (List.Mem.head _)))) l
    exact ⟨evenShort hi,ih (fun y hy => h y (List.Mem.tail _ hy))⟩

theorem ioLengths (j i : Nat) (ys : List Nat) :
    let a := selection j ys i
    a.value.fst.length = j ∧ a.value.snd.length = j := by
  have t := (eachLength (column j (names j i).value (fun k => k))
    (List.range j) (firstKey j i)).trans (rangeSize j)
  have u := (eachLength (column j (names j i).value (fun k => ys.getD k 0))
    (List.range j) (secondKey j i)).trans (rangeSize j)
  exact ⟨t,u⟩

theorem selectionReady {d j i : Nat} {ys : List Nat} (p : Constants) (addr : Bus)
    (pos : 0 < i) (a : Trial.Ready d addr) (width : j ≤ addr.length)
    (h : K ((selection j ys i).next+j) ≤ d) (l : j ≤ d) :
    Ready (pins p addr j i ys) j d := by
  have b := selectionLaw j i ys pos
  have u := ioLengths j i ys
  have v := Nat.le_trans (kMono (Nat.le_add_right _ _)) h
  exact ⟨earlySmall b.earlyIn v,earlySmall b.earlyOut v,u.left,u.right,a,width,h,l⟩
#print axioms earlySmall
#print axioms ioLengths
#print axioms selectionReady
end SatReview.Gen.Hist.VM.Socket
