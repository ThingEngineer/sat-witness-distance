import ForgeMatch
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def witness (a b : Bits) := twin (packetWord a []) (packetWord b [])
theorem witnessLaw (a b : Bits) : witness a b = true ↔ a = b := by
  apply Iff.trans (twinLaw _ _)
  constructor
  · intro e
    have z := congrArg (fun t => unframe t []) e
    dsimp only [packetWord] at z
    rw [unframeLaw,unframeLaw,undo,undo] at z
    exact congrArg Prod.fst z
  · intro e
    rw [e]

def two (i j : Nat) : Block :=
  let f := together (together (Budget.fixed 1) (lin 4 1)) (lin 2 1)
  let g := lin 2 1
  ⟨connect (spillCode (i+2) 0) (connect (spillCode (j+2) 1) compareCode),
    _,together f (together f (together (together g g) (Budget.fixed 5)))⟩

theorem wordSize (a : Bits) : (packetWord a []).length = 2*a.length+1 := by
  rw [packetWord,frameLength,revLen,List.length_nil,Nat.add_zero,Nat.add_zero a.length]

theorem testAt {i j d : Nat} {F : Bits → Bits → Bank} (h : PairAt i j F)
    (a b t : Bits) (l : a.length ≤ d) (k : b.length ≤ d) :
    Good d (two (i+1) (j+1)) (t::F a b) ((witness a b::t)::F a b) := by
  let y := packetWord a []
  let z := packetWord b []
  let f := fun u v => v::[]::t::F u b
  let g := fun u v => y::v::t::F a u
  have h1 : PairAt (i+3) 0 f :=
    ⟨fun v => shifted (h.left b) [v,[],t],fun u => ⟨[],[]::t::F u b,rfl,fun _ => rfl⟩⟩
  have h2 : PairAt (j+3) 1 g :=
    ⟨fun v => shifted (h.right a) [y,v,t],fun u => ⟨[y],t::F a u,rfl,fun _ => rfl⟩⟩
  have u := twinRun y z t (F a b)
  have l1 : y.length ≤ 2*d+1 := by rw [wordSize]; exact Nat.succ_le_succ (Nat.mul_le_mul_left _ l)
  have l2 : z.length ≤ 2*d+1 := by rw [wordSize]; exact Nat.succ_le_succ (Nat.mul_le_mul_left _ k)
  exact ⟨(spillRun h1 a [] l).thenRun ((spillRun h2 b [] k).thenRun
    (u.grow (Nat.add_le_add_right (Nat.add_le_add l1 l2) 5)))⟩
#print axioms witnessLaw
#print axioms wordSize
#print axioms testAt
end SatReview.Gen.Hist.VM.Forge
