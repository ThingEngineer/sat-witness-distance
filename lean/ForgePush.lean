import ForgePull
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def stash := spill 4 8 ;; spill 5 8 ;; spill 6 8 ;; put 8 true
theorem stashOk {n d : Nat} (l : n ≤ d) (x y z : Lit n) (v0 v1 v2 v3 v7 t : Bits) (r : Bank) :
    Good d stash (v0::v1::v2::v3::(signed x)::(signed y)::(signed z)::v7::t::r)
      (v0::v1::v2::v3::(signed x)::(signed y)::(signed z)::v7::(true::encClause [x,y,z] t)::r) := by
  exact (saveAt (i:=4) (j:=8) (F:=fun U V => v0::v1::v2::v3::U::(signed y)::(signed z)::v7::V::r) ⟨fun V => ⟨[v0,v1,v2,v3],(signed y)::(signed z)::v7::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,U,(signed y),(signed z),v7],r,rfl,fun _ => rfl⟩⟩ (signed x) t (litBound l x)).next (
    (saveAt (i:=5) (j:=8) (F:=fun U V => v0::v1::v2::v3::(signed x)::U::(signed z)::v7::V::r) ⟨fun V => ⟨[v0,v1,v2,v3,(signed x)],(signed z)::v7::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,(signed x),U,(signed z),v7],r,rfl,fun _ => rfl⟩⟩ (signed y) (packetWord (signed x) t) (litBound l y)).next (
    (saveAt (i:=6) (j:=8) (F:=fun U V => v0::v1::v2::v3::(signed x)::(signed y)::U::v7::V::r) ⟨fun V => ⟨[v0,v1,v2,v3,(signed x),(signed y)],v7::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,(signed x),(signed y),U,v7],r,rfl,fun _ => rfl⟩⟩ (signed z) (packetWord (signed y) (packetWord (signed x) t)) (litBound l z)).next (
    write d [v0,v1,v2,v3,(signed x),(signed y),(signed z),v7] (packetWord (signed z) (packetWord (signed y) (packetWord (signed x) t))) (r) true)))

def replaceRow := spill 4 7 ;; spill 5 7 ;; spill 6 7 ;; put 7 true
theorem replaceRowOk {n d : Nat} (l : n ≤ d) (x y z : Lit n) (v0 v1 v2 v3 t : Bits) (r : Bank) :
    Good d replaceRow (v0::v1::v2::v3::(signed x)::(signed y)::(signed z)::t::r)
      (v0::v1::v2::v3::(signed x)::(signed y)::(signed z)::(true::encClause [x,y,z] t)::r) := by
  exact (saveAt (i:=4) (j:=7) (F:=fun U V => v0::v1::v2::v3::U::(signed y)::(signed z)::V::r) ⟨fun V => ⟨[v0,v1,v2,v3],(signed y)::(signed z)::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,U,(signed y),(signed z)],r,rfl,fun _ => rfl⟩⟩ (signed x) t (litBound l x)).next (
    (saveAt (i:=5) (j:=7) (F:=fun U V => v0::v1::v2::v3::(signed x)::U::(signed z)::V::r) ⟨fun V => ⟨[v0,v1,v2,v3,(signed x)],(signed z)::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,(signed x),U,(signed z)],r,rfl,fun _ => rfl⟩⟩ (signed y) (packetWord (signed x) t) (litBound l y)).next (
    (saveAt (i:=6) (j:=7) (F:=fun U V => v0::v1::v2::v3::(signed x)::(signed y)::U::V::r) ⟨fun V => ⟨[v0,v1,v2,v3,(signed x),(signed y)],V::r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,(signed x),(signed y),U],r,rfl,fun _ => rfl⟩⟩ (signed z) (packetWord (signed y) (packetWord (signed x) t)) (litBound l z)).next (
    write d [v0,v1,v2,v3,(signed x),(signed y),(signed z)] (packetWord (signed z) (packetWord (signed y) (packetWord (signed x) t))) (r) true)))

def keep := spill 1 7 ;; spill 2 7 ;; spill 3 7 ;; put 7 true
theorem keepOk {n d : Nat} (l : n ≤ d) (x y z : Lit n) (v0 v4 v5 v6 t : Bits) (r : Bank) :
    Good d keep (v0::(signed x)::(signed y)::(signed z)::v4::v5::v6::t::r)
      (v0::(signed x)::(signed y)::(signed z)::v4::v5::v6::(true::encClause [x,y,z] t)::r) := by
  exact (saveAt (i:=1) (j:=7) (F:=fun U V => v0::U::(signed y)::(signed z)::v4::v5::v6::V::r) ⟨fun V => ⟨[v0],(signed y)::(signed z)::v4::v5::v6::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,U,(signed y),(signed z),v4,v5,v6],r,rfl,fun _ => rfl⟩⟩ (signed x) t (litBound l x)).next (
    (saveAt (i:=2) (j:=7) (F:=fun U V => v0::(signed x)::U::(signed z)::v4::v5::v6::V::r) ⟨fun V => ⟨[v0,(signed x)],(signed z)::v4::v5::v6::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,(signed x),U,(signed z),v4,v5,v6],r,rfl,fun _ => rfl⟩⟩ (signed y) (packetWord (signed x) t) (litBound l y)).next (
    (saveAt (i:=3) (j:=7) (F:=fun U V => v0::(signed x)::(signed y)::U::v4::v5::v6::V::r) ⟨fun V => ⟨[v0,(signed x),(signed y)],v4::v5::v6::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,(signed x),(signed y),U,v4,v5,v6],r,rfl,fun _ => rfl⟩⟩ (signed z) (packetWord (signed y) (packetWord (signed x) t)) (litBound l z)).next (
    write d [v0,(signed x),(signed y),(signed z),v4,v5,v6] (packetWord (signed z) (packetWord (signed y) (packetWord (signed x) t))) (r) true)))
#print axioms stashOk
#print axioms replaceRowOk
#print axioms keepOk
end SatReview.Gen.Hist.VM.Forge
