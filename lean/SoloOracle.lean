import SoloPrice
namespace SatReview.Gen.Hist.VM.Solo
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def oracle (m : Program) : Piece := ⟨oracleCode m,(oracleBudget m.clock).clock⟩
def reply (m : Program) (d : Input) := (run m (restrictedPacket d) []).snd
def recordOne (m : Program) (d : Input) := packetWord (reply m d) []
def call (m : Program) := Flow.join reader (Flow.join (oracle m) (Enclose.store 1 6))
def slots (x y : Bits) (r : Bank) := []::x::[]::[]::[]::[]::y::[]::[]::[]::r
theorem invoke (m : Program) (x : Bits) (r : Bank) :
    Active.RunsOn (oracle m) (headBank x r) (slots (run m x []).snd [] r) := by
  have t := oracleRun m x ([]::[]::[]::[]::[]::[]::r)
  exact t.weaken (Nat.le_trans ((oracleBudget m.clock).covers _)
    (monotoneClock _ (frameFits _ _).left))
theorem recordOk (x : Bits) (r : Bank) :
    Active.RunsOn (Enclose.store 1 6) (slots x [] r) (Query.output [] (packetWord x []) r) := by
  have p : PairAt 1 6 (fun u v => slots u v r) :=
    ⟨fun v => ⟨[[]],[]::[]::[]::[]::v::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun u => ⟨[[],u,[],[],[],[]],[]::[]::[]::r,rfl,fun _ => rfl⟩⟩
  exact Enclose.storeOk p x [] (.tail _ (.head _))
theorem runCall (m : Program) (d : Input) (r : Bank) :
    Active.RunsOn (call m) (waiting (compact d) [] r) (Query.output [] (recordOne m d) r) :=
  Active.chain (Solo.ready d r) (Active.chain (invoke m _ r) (recordOk _ r))
theorem reads (m : Program) (d : Input) (i : Fin (owners d).length) :
    readBit (reply m d) i.val = classAnswer m d i := rfl
#print axioms invoke
#print axioms recordOk
#print axioms runCall
#print axioms reads
end SatReview.Gen.Hist.VM.Solo
