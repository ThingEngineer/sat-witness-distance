import ForgeThree
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem sameRun {n d : Nat} (l : n ≤ d) (a b c x y z : Lit n) (r : Bank) :
    ChecksBit d matchBoth (signed a::signed b::signed c::signed x::signed y::signed z::r)
      (sameTest [a,b,c] [x,y,z]) := by
  have ha := checkThree or false
    (compareAt (i:=0) (j:=3) (F:=fun U V => U::(signed b)::(signed c)::V::(signed y)::(signed z)::r) ⟨fun V => ⟨[],(signed b)::(signed c)::V::(signed y)::(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[U,(signed b),(signed c)],(signed y)::(signed z)::r,rfl,fun _ => rfl⟩⟩ a x l)
    (compareAt (i:=0) (j:=4) (F:=fun U V => U::(signed b)::(signed c)::(signed x)::V::(signed z)::r) ⟨fun V => ⟨[],(signed b)::(signed c)::(signed x)::V::(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[U,(signed b),(signed c),(signed x)],(signed z)::r,rfl,fun _ => rfl⟩⟩ a y l)
    (compareAt (i:=0) (j:=5) (F:=fun U V => U::(signed b)::(signed c)::(signed x)::(signed y)::V::r) ⟨fun V => ⟨[],(signed b)::(signed c)::(signed x)::(signed y)::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[U,(signed b),(signed c),(signed x),(signed y)],r,rfl,fun _ => rfl⟩⟩ a z l)
  have hb := checkThree or false
    (compareAt (i:=1) (j:=3) (F:=fun U V => (signed a)::U::(signed c)::V::(signed y)::(signed z)::r) ⟨fun V => ⟨[(signed a)],(signed c)::V::(signed y)::(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a),U,(signed c)],(signed y)::(signed z)::r,rfl,fun _ => rfl⟩⟩ b x l)
    (compareAt (i:=1) (j:=4) (F:=fun U V => (signed a)::U::(signed c)::(signed x)::V::(signed z)::r) ⟨fun V => ⟨[(signed a)],(signed c)::(signed x)::V::(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a),U,(signed c),(signed x)],(signed z)::r,rfl,fun _ => rfl⟩⟩ b y l)
    (compareAt (i:=1) (j:=5) (F:=fun U V => (signed a)::U::(signed c)::(signed x)::(signed y)::V::r) ⟨fun V => ⟨[(signed a)],(signed c)::(signed x)::(signed y)::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a),U,(signed c),(signed x),(signed y)],r,rfl,fun _ => rfl⟩⟩ b z l)
  have hc := checkThree or false
    (compareAt (i:=2) (j:=3) (F:=fun U V => (signed a)::(signed b)::U::V::(signed y)::(signed z)::r) ⟨fun V => ⟨[(signed a),(signed b)],V::(signed y)::(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a),(signed b),U],(signed y)::(signed z)::r,rfl,fun _ => rfl⟩⟩ c x l)
    (compareAt (i:=2) (j:=4) (F:=fun U V => (signed a)::(signed b)::U::(signed x)::V::(signed z)::r) ⟨fun V => ⟨[(signed a),(signed b)],(signed x)::V::(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a),(signed b),U,(signed x)],(signed z)::r,rfl,fun _ => rfl⟩⟩ c y l)
    (compareAt (i:=2) (j:=5) (F:=fun U V => (signed a)::(signed b)::U::(signed x)::(signed y)::V::r) ⟨fun V => ⟨[(signed a),(signed b)],(signed x)::(signed y)::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a),(signed b),U,(signed x),(signed y)],r,rfl,fun _ => rfl⟩⟩ c z l)
  have hx := checkThree or false
    (compareAt (i:=3) (j:=0) (F:=fun U V => V::(signed b)::(signed c)::U::(signed y)::(signed z)::r) ⟨fun V => ⟨[V,(signed b),(signed c)],(signed y)::(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[],(signed b)::(signed c)::U::(signed y)::(signed z)::r,rfl,fun _ => rfl⟩⟩ x a l)
    (compareAt (i:=3) (j:=1) (F:=fun U V => (signed a)::V::(signed c)::U::(signed y)::(signed z)::r) ⟨fun V => ⟨[(signed a),V,(signed c)],(signed y)::(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a)],(signed c)::U::(signed y)::(signed z)::r,rfl,fun _ => rfl⟩⟩ x b l)
    (compareAt (i:=3) (j:=2) (F:=fun U V => (signed a)::(signed b)::V::U::(signed y)::(signed z)::r) ⟨fun V => ⟨[(signed a),(signed b),V],(signed y)::(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a),(signed b)],U::(signed y)::(signed z)::r,rfl,fun _ => rfl⟩⟩ x c l)
  have hy := checkThree or false
    (compareAt (i:=4) (j:=0) (F:=fun U V => V::(signed b)::(signed c)::(signed x)::U::(signed z)::r) ⟨fun V => ⟨[V,(signed b),(signed c),(signed x)],(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[],(signed b)::(signed c)::(signed x)::U::(signed z)::r,rfl,fun _ => rfl⟩⟩ y a l)
    (compareAt (i:=4) (j:=1) (F:=fun U V => (signed a)::V::(signed c)::(signed x)::U::(signed z)::r) ⟨fun V => ⟨[(signed a),V,(signed c),(signed x)],(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a)],(signed c)::(signed x)::U::(signed z)::r,rfl,fun _ => rfl⟩⟩ y b l)
    (compareAt (i:=4) (j:=2) (F:=fun U V => (signed a)::(signed b)::V::(signed x)::U::(signed z)::r) ⟨fun V => ⟨[(signed a),(signed b),V,(signed x)],(signed z)::r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a),(signed b)],(signed x)::U::(signed z)::r,rfl,fun _ => rfl⟩⟩ y c l)
  have hz := checkThree or false
    (compareAt (i:=5) (j:=0) (F:=fun U V => V::(signed b)::(signed c)::(signed x)::(signed y)::U::r) ⟨fun V => ⟨[V,(signed b),(signed c),(signed x),(signed y)],r,rfl,fun _ => rfl⟩,fun U => ⟨[],(signed b)::(signed c)::(signed x)::(signed y)::U::r,rfl,fun _ => rfl⟩⟩ z a l)
    (compareAt (i:=5) (j:=1) (F:=fun U V => (signed a)::V::(signed c)::(signed x)::(signed y)::U::r) ⟨fun V => ⟨[(signed a),V,(signed c),(signed x),(signed y)],r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a)],(signed c)::(signed x)::(signed y)::U::r,rfl,fun _ => rfl⟩⟩ z b l)
    (compareAt (i:=5) (j:=2) (F:=fun U V => (signed a)::(signed b)::V::(signed x)::(signed y)::U::r) ⟨fun V => ⟨[(signed a),(signed b),V,(signed x),(signed y)],r,rfl,fun _ => rfl⟩,fun U => ⟨[(signed a),(signed b)],(signed x)::(signed y)::U::r,rfl,fun _ => rfl⟩⟩ z c l)
  exact pairRun and (checkThree and true ha hb hc) (checkThree and true hx hy hz)
#print axioms sameRun
end SatReview.Gen.Hist.VM.Forge
