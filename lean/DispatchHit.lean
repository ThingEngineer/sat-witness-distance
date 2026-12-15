import DispatchClear
namespace SatReview.Gen.Hist.VM.Dispatch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def hit := Flow.join (Dispatch.clear 2) (Flow.join (Dispatch.clear 3)
  (Flow.join (Enclose.store 0 2) (Flow.join (Enclose.reader 2 1 false)
    (Flow.join (Enclose.store 5 2) (Enclose.reader 2 0 false)))))
theorem hitOk (x z j w : Bits) :
    Active.RunsOn hit (pending x z j w) (w::x::VM.zeros 9) := by
  have a := clearOk [x,[]] z [j,[],w,[],[],[],[],[]]
  have b := clearOk [x,[],[]] j [[],w,[],[],[],[],[]]
  have c := Enclose.storeOk (i:=0) (j:=2) (F:=fun U V => [U,[],V,[],[],w,[],[],[],[],[]])
    ⟨fun V => ⟨[],[[],V,[],[],w,[],[],[],[],[]],rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[]],[[],[],w,[],[],[],[],[]],rfl,fun _ => rfl⟩⟩ x [] (.head _)
  have d := Enclose.readOk (i:=2) (j:=1) (F:=fun U V => [[],V,U,[],[],w,[],[],[],[],[]])
    ⟨fun V => ⟨[[],V],[[],[],w,[],[],[],[],[]],rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],[U,[],[],w,[],[],[],[],[]],rfl,fun _ => rfl⟩⟩ false x [] (.tail _ (.tail _ (.head _)))
  have e := Enclose.storeOk (i:=5) (j:=2) (F:=fun U V => [[],x,V,[],[],U,[],[],[],[],[]])
    ⟨fun V => ⟨[[],x,V,[],[]],[[],[],[],[],[]],rfl,fun _ => rfl⟩,
     fun U => ⟨[[],x],[[],[],U,[],[],[],[],[]],rfl,fun _ => rfl⟩⟩ w [] (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have g := Enclose.readOk (i:=2) (j:=0) (F:=fun U V => [V,x,U,[],[],[],[],[],[],[],[]])
    ⟨fun V => ⟨[V,x],[[],[],[],[],[],[],[],[]],rfl,fun _ => rfl⟩,
     fun U => ⟨[],[x,U,[],[],[],[],[],[],[],[]],rfl,fun _ => rfl⟩⟩ false w [] (.tail _ (.tail _ (.head _)))
  exact Active.chain a (Active.chain b (Active.chain c (Active.chain d (Active.chain e g))))
#print axioms hitOk
end SatReview.Gen.Hist.VM.Dispatch
