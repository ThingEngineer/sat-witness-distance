import CharacterStep
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def save := Forge.fork 3 (fun b => put 0 b)
def column := Start.twin 4 2 ;; put 3 true ;; each 1 body ;; Character.save
def desk (w c u : Bits) (r : Bank) := w::c::[]::[]::u::r
def tokenAt (k a : Nat) (s : Bits) := true::frame (Direct.word k a) s
theorem columnOk {d k : Nat} (a t : Nat) (w s : Bits) (r : Bank) (l : k ≤ d) :
    Forge.Walk d 1 column 1 (desk w (tokenAt k a s) (Direct.word k t) r)
      (desk (Walsh.character k a t::w) s (Direct.word k t) r) := by
  let y := Direct.word k t
  let c := frame (Direct.word k a) s
  let z := Walsh.character k a t
  have m : y.length ≤ d := Nat.le_trans (Nat.le_of_eq (serializeLength k (asBit t))) l
  have u := twinOk (i:=3) (j:=1) (F:=fun U V => c::V::[]::U::r)
    ⟨fun V => ⟨[c,V,[]],r,rfl,fun _ => rfl⟩,fun U => ⟨[c],[]::U::r,rfl,fun _ => rfl⟩⟩ y w m
  have h := Forge.Walk.exit [w] s ([]::[z]::y::r) (runBits d k a t w s true (y::r)) l
  have b := chooseBit [w,s,[]] [] (y::r) z (fun v => put 0 v) (write d [] w (s::[]::[]::y::r) z)
  exact once [w] c ([]::[]::y::r) (u.next ((write d [w,c,y] [] (y::r) true).next (h.next b)))
#print axioms columnOk
end SatReview.Gen.Hist.VM.Character
