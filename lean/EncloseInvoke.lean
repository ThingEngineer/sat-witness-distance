import EncloseWrite
namespace SatReview.Gen.Hist.VM.Enclose
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def bundle := Flow.join (store 5 4) (store 1 4)
def start (x y z j a : Bits) (r : Bank) := x::y::z::j::[]::a::[]::[]::r
def packed (x y z j a : Bits) (r : Bank) := x::[]::z::j::payload y a::[]::[]::[]::r
theorem bundleOk (x y z j a : Bits) (r : Bank) :
    Active.RunsOn bundle (Enclose.start x y z j a r) (packed x y z j a r) := by
  have i : PairAt 5 4 (fun u v => x::y::z::j::v::u::[]::[]::r) :=
    ⟨fun v => ⟨[x,y,z,j,v],[]::[]::r,rfl,fun _ => rfl⟩,
     fun u => ⟨[x,y,z,j],u::[]::[]::r,rfl,fun _ => rfl⟩⟩
  have k : PairAt 1 4 (fun u v => x::u::z::j::v::[]::[]::[]::r) :=
    ⟨fun v => ⟨[x],z::j::v::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun u => ⟨[x,u,z,j],[]::[]::[]::r,rfl,fun _ => rfl⟩⟩
  exact Active.chain (storeOk i a [] (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (storeOk k y (packetWord a []) (.tail _ (.head _)))
def invoke (p : Program) : Piece := ⟨rebase 4 (oracleCode p),(oracleBudget p.clock).clock⟩
def response (p : Program) (y a : Bits) := (run p (payload y a) []).snd
def call (p : Program) := Flow.join bundle (invoke p)
theorem total (p : Program) (x y z j a : Bits) (r : Bank) :
    Active.RunsOn (call p) (Enclose.start x y z j a r)
      (Enclose.start x [] z j (response p y a) r) := by
  have t := oracleRun p (payload y a) r
  have u := Bypass.component (x:=payload y a) (r:=packed x y z j a r) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have v := Nat.le_trans ((oracleBudget p.clock).covers (payload y a).length)
    (monotoneClock (oracleBudget p.clock).clock u)
  apply Active.chain (bundleOk x y z j a r)
  exact runSafe [x,[],z,j] (Runs.grow t v)
#print axioms bundleOk
#print axioms total
end SatReview.Gen.Hist.VM.Enclose
