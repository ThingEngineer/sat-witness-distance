import ForgeEncoding
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def see := fetch 7 6 ;; fetch 7 5 ;; fetch 7 4
theorem seeOk {n d : Nat} (l : n ≤ d) (x y z : Lit n) (v0 v1 v2 v3 : Bits) (r : Bank) :
    Good d see (v0::v1::v2::v3::[]::[]::[]::(encClause [x,y,z] t)::r)
      (v0::v1::v2::v3::(signed x)::(signed y)::(signed z)::t::r) := by
  exact (fetchAt (i:=7) (j:=6) (F:=fun U V => v0::v1::v2::v3::[]::[]::V::U::r) ⟨fun V => ⟨[v0,v1,v2,v3,[],[],V],r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,[],[]],U::r,rfl,fun _ => rfl⟩⟩ (signed z) (packetWord (signed y) (packetWord (signed x) t)) (litBound l z)).next (
    (fetchAt (i:=7) (j:=5) (F:=fun U V => v0::v1::v2::v3::[]::V::(signed z)::U::r) ⟨fun V => ⟨[v0,v1,v2,v3,[],V,(signed z)],r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,[]],(signed z)::U::r,rfl,fun _ => rfl⟩⟩ (signed y) (packetWord (signed x) t) (litBound l y)).next (
    fetchAt (i:=7) (j:=4) (F:=fun U V => v0::v1::v2::v3::V::(signed y)::(signed z)::U::r) ⟨fun V => ⟨[v0,v1,v2,v3,V,(signed y),(signed z)],r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3],(signed y)::(signed z)::U::r,rfl,fun _ => rfl⟩⟩ (signed x) t (litBound l x)))

def recover := fetch 8 6 ;; fetch 8 5 ;; fetch 8 4
theorem recoverOk {n d : Nat} (l : n ≤ d) (x y z : Lit n) (v0 v1 v2 v3 v7 : Bits) (r : Bank) :
    Good d recover (v0::v1::v2::v3::[]::[]::[]::v7::(encClause [x,y,z] t)::r)
      (v0::v1::v2::v3::(signed x)::(signed y)::(signed z)::v7::t::r) := by
  exact (fetchAt (i:=8) (j:=6) (F:=fun U V => v0::v1::v2::v3::[]::[]::V::v7::U::r) ⟨fun V => ⟨[v0,v1,v2,v3,[],[],V,v7],r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,[],[]],v7::U::r,rfl,fun _ => rfl⟩⟩ (signed z) (packetWord (signed y) (packetWord (signed x) t)) (litBound l z)).next (
    (fetchAt (i:=8) (j:=5) (F:=fun U V => v0::v1::v2::v3::[]::V::(signed z)::v7::U::r) ⟨fun V => ⟨[v0,v1,v2,v3,[],V,(signed z),v7],r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3,[]],(signed z)::v7::U::r,rfl,fun _ => rfl⟩⟩ (signed y) (packetWord (signed x) t) (litBound l y)).next (
    fetchAt (i:=8) (j:=4) (F:=fun U V => v0::v1::v2::v3::V::(signed y)::(signed z)::v7::U::r) ⟨fun V => ⟨[v0,v1,v2,v3,V,(signed y),(signed z),v7],r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,v1,v2,v3],(signed y)::(signed z)::v7::U::r,rfl,fun _ => rfl⟩⟩ (signed x) t (litBound l x)))

def pick := fetch 9 3 ;; fetch 9 2 ;; fetch 9 1
theorem pickOk {n d : Nat} (l : n ≤ d) (x y z : Lit n) (v0 v4 v5 v6 v7 v8 : Bits) (r : Bank) :
    Good d pick (v0::[]::[]::[]::v4::v5::v6::v7::v8::(encClause [x,y,z] t)::r)
      (v0::(signed x)::(signed y)::(signed z)::v4::v5::v6::v7::v8::t::r) := by
  exact (fetchAt (i:=9) (j:=3) (F:=fun U V => v0::[]::[]::V::v4::v5::v6::v7::v8::U::r) ⟨fun V => ⟨[v0,[],[],V,v4,v5,v6,v7,v8],r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,[],[]],v4::v5::v6::v7::v8::U::r,rfl,fun _ => rfl⟩⟩ (signed z) (packetWord (signed y) (packetWord (signed x) t)) (litBound l z)).next (
    (fetchAt (i:=9) (j:=2) (F:=fun U V => v0::[]::V::(signed z)::v4::v5::v6::v7::v8::U::r) ⟨fun V => ⟨[v0,[],V,(signed z),v4,v5,v6,v7,v8],r,rfl,fun _ => rfl⟩,fun U => ⟨[v0,[]],(signed z)::v4::v5::v6::v7::v8::U::r,rfl,fun _ => rfl⟩⟩ (signed y) (packetWord (signed x) t) (litBound l y)).next (
    fetchAt (i:=9) (j:=1) (F:=fun U V => v0::V::(signed y)::(signed z)::v4::v5::v6::v7::v8::U::r) ⟨fun V => ⟨[v0,V,(signed y),(signed z),v4,v5,v6,v7,v8],r,rfl,fun _ => rfl⟩,fun U => ⟨[v0],(signed y)::(signed z)::v4::v5::v6::v7::v8::U::r,rfl,fun _ => rfl⟩⟩ (signed x) t (litBound l x)))
#print axioms seeOk
#print axioms recoverOk
#print axioms pickOk
end SatReview.Gen.Hist.VM.Forge
