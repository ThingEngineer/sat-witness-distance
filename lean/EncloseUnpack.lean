import EncloseReader
namespace SatReview.Gen.Hist.VM.Enclose
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def reader (i j : Nat) (tag : Bool) : Piece := ⟨readCode i j tag,(lin 3 2).clock⟩
variable {i j : Nat} {F : Bits → Bits → Bank}
theorem readOk (g : PairAt i j F) (tag : Bool) (a t : Bits)
    (h : packetWord a t ∈ F (packetWord a t) []) :
    Active.RunsOn (reader i j tag) (F (packetWord a t) []) (F t (tagged tag a)) := by
  have w := walk g tag (rev a []) [] t
  dsimp only at w
  rw [revLen,List.length_nil,Nat.add_zero,undo] at w
  have l := Bypass.component h
  have u : a.length ≤ (packetWord a t).length := by
    rw [packetLen,Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
  exact w.weaken (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.le_trans u l)) 2)
    ((lin 3 2).covers _))
def payload (y b : Bits) := packetWord y (packetWord b [])
def unpack := Flow.join (reader 0 5 false) (reader 0 6 false)
theorem unpackOk (y b : Bits) :
    Active.RunsOn Enclose.unpack (payload y b::VM.zeros 52)
      (arena (Launch.input ⟨[],y,b,[]⟩ [])) := by
  have a : PairAt 0 5 (fun u v => u::[]::[]::[]::[]::v::VM.zeros 47) :=
    ⟨fun v => ⟨[],[]::[]::[]::[]::v::VM.zeros 47,rfl,fun _ => rfl⟩,
     fun u => ⟨[u,[],[],[],[]],VM.zeros 47,rfl,fun _ => rfl⟩⟩
  have c : PairAt 0 6 (fun u v => u::[]::[]::[]::[]::y::v::VM.zeros 46) :=
    ⟨fun v => ⟨[],[]::[]::[]::[]::y::v::VM.zeros 46,rfl,fun _ => rfl⟩,
     fun u => ⟨[u,[],[],[],[],y],VM.zeros 46,rfl,fun _ => rfl⟩⟩
  exact Active.chain (readOk a false y (packetWord b []) (.head _))
    (readOk c false b [] (.head _))
#print axioms readOk
#print axioms unpackOk
end SatReview.Gen.Hist.VM.Enclose
