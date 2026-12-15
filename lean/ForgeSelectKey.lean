import ForgeReadKey
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def capture (v : Bool) := if v then spill 1 4 ;; put 4 true else pass
theorem captureOk {d : Nat} (i b g u t m e j : Bits) (r : Bank) (l : i.length ≤ d) (v : Bool) :
    Good d (fork 0 capture) (table [v] i b g u t m e j r)
      (table [] i b (if v then token i g else g) u t m e j r) := by
  apply chooseBit [] [] (i::b::[]::g::u::[]::[]::[]::t::m::e::j::r) v capture
  cases v with
  | false => exact idle _ _
  | true =>
    exact (saveAt (i:=1) (j:=4) (F:=fun U V => []::U::b::[]::V::u::[]::[]::[]::t::m::e::j::r) ⟨fun V => ⟨[[]],b::[]::V::u::[]::[]::[]::t::m::e::j::r,rfl,fun _ => rfl⟩,fun U => ⟨[[],U,b,[]],u::[]::[]::[]::t::m::e::j::r,rfl,fun _ => rfl⟩⟩ i g l).next (
    write d [[],i,b,[]] (packetWord i g) (u::[]::[]::[]::t::m::e::j::r) true)

theorem keyAgree (x y : Nat) : witness (binary x) (binary y) = true ↔ x = y :=
  Iff.trans (witnessLaw _ _) ⟨fun h => binInject h,congrArg binary⟩

theorem tagPoint {n d : Nat} (a : Entry n) (j : Nat) (l : a.snd.val ≤ d)
    (acc : Group n) (u t m e : Bits) (r : Bank) :
    let i := point a.snd
    let b := binary (key a.fst)
    let f := binary j
    Good d (fork 0 capture) (table [witness b f] i b (points acc) u t m e f r)
      (table [] i b (points (if key a.fst = j then a.snd::acc else acc)) u t m e f r) := by
  have p := captureOk (point a.snd) (binary (key a.fst)) (points acc) u t m e (binary j) r
    (Nat.le_trans (binSize _) l) (witness (binary (key a.fst)) (binary j))
  dsimp only
  cases decEq (key a.fst) j with
  | isTrue h =>
    rw [if_pos ((keyAgree _ _).mpr h)] at p
    rw [if_pos h]
    exact p
  | isFalse h =>
    rw [if_neg (fun z => h ((keyAgree _ _).mp z))] at p
    rw [if_neg h]
    exact p
#print axioms captureOk
#print axioms keyAgree
#print axioms tagPoint
end SatReview.Gen.Hist.VM.Forge
