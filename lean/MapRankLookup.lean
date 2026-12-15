import MapRankLookupIn
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def skip := eat 4 ;; Quotas.skip
def focus := each 7 MapRank.skip ;; put 7 false
def pick := eat 4 ;; fetch 4 1 ;; Quotas.skipList ;; eat 7
def lookup := focus ;; MapRank.pick
def head (f s : Bits) : Head := ⟨[],[],f,s⟩
def found (f s z a : Bits) (r : Bank) := []::a::f::s::z::[]::[]::[]::r
variable {d : Nat} (f s z : Bits) (r : Bank)
theorem dropOne (n : Nat) (t : Bits) (k : Nat) (l : (putNumber n t).length ≤ d) :
    Good d MapRank.skip (Quotas.desk (MapRank.head f s) (true::putNumber n t) k r)
      (Quotas.desk (MapRank.head f s) t k r) :=
  (dropBit d [[],[],f,s] (putNumber n t) (Quotas.suffix k r) true).next
    (Quotas.dropOne (MapRank.head f s) k n t r l)
theorem take (n : Nat) (xs : List Nat) (l : (putNumber n (putList putNumber xs z)).length ≤ d) :
    Good d MapRank.pick (Quotas.desk (MapRank.head f s)
      (true::putNumber n (putList putNumber xs z)) 0 r)
      (found f s z (Forge.binary n) r) := by
  let a := Forge.binary n
  let t := putList putNumber xs z
  let h : Head := ⟨[],a,f,s⟩
  let u := Quotas.suffix 0 r
  have q := Matrix.divide a t l
  have y := dropBit d [[],[],f,s] (putNumber n t) u true
  have b := fetchAt (i:=4) (j:=1) (F:=fun U V => []::V::f::s::U::u)
    ⟨fun V => ⟨[[],V,f,s],u,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],f::s::U::u,rfl,fun _ => rfl⟩⟩ a t q.left
  have m := Nat.le_trans (listMinimum putNumber numberMonotone xs z) q.right
  have g := Forge.Walk.exit (Quotas.front h) z u (Quotas.walk h 0 xs z r q.right)
    (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) m)
  exact y.next (b.next (g.next (dropBit d [[],a,f,s,z,[],[]] [] r false)))
#print axioms dropOne
#print axioms take
end SatReview.Gen.Hist.VM.MapRank
