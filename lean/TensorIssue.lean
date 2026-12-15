import TensorNode
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def issue := node 2 3 11 true true false ;; Start.twin 1 8 ;; Signal.bump ;; node 2 3 11 true false true ;; Start.twin 1 9 ;; Signal.bump ;; node 2 3 11 false true true ;; Start.twin 1 10 ;; Signal.bump ;; node 8 9 10 true true true ;; wipe 8 ;; wipe 9 ;; wipe 10
def issued (x y : Aux) (i : Nat) (g : Bits) := tape ((timesLog x y i).gates) g
def spare (r : Bank) : Bank := []::[]::[]::[]::r
theorem issueOk {d i : Nat} (x y : Nat) (g u a b s : Bits) (r : Bank)
    (p : (Signal.digit x).length ≤ d) (q : (Signal.digit y).length ≤ d) (l : 2*(i+4) ≤ d) :
    Good d issue (g::Signal.digit i::Signal.digit x::Signal.digit y::u::a::b::s::spare r)
      (issued (aux x) (aux y) i g::Signal.digit (i+3)::Signal.digit x::Signal.digit y::u::a::b::s::spare r) := by
  let X := Signal.digit x
  let Y := Signal.digit y
  let K0 := Signal.digit (i+0)
  have h0b : 2*(i+0) ≤ d := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (by decide : 0 ≤ 4) i)) l
  have l0 : K0.length ≤ d := Nat.le_trans (binSize _) h0b
  let K1 := Signal.digit (i+1)
  have h1b : 2*(i+1) ≤ d := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (by decide : 1 ≤ 4) i)) l
  have l1 : K1.length ≤ d := Nat.le_trans (binSize _) h1b
  let K2 := Signal.digit (i+2)
  have h2b : 2*(i+2) ≤ d := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (by decide : 2 ≤ 4) i)) l
  have l2 : K2.length ≤ d := Nat.le_trans (binSize _) h2b
  let K3 := Signal.digit (i+3)
  have h3b : 2*(i+3) ≤ d := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (by decide : 3 ≤ 4) i)) l
  have l3 : K3.length ≤ d := Nat.le_trans (binSize _) h3b
  let G0 := pushGate (.maj (aux x) (aux y) (inv Gen.root) (i+0) false) g
  let G1 := pushGate (.maj (aux x) (inv (aux y)) (Gen.root) (i+1) false) G0
  let G2 := pushGate (.maj (inv (aux x)) (aux y) (Gen.root) (i+2) false) G1
  let G3 := pushGate (.maj (aux i) (aux (i+1)) (aux (i+2)) (i+3) false) G2
  have h0 := nodeOk (i:=2) (j:=3) (k:=11) (n:=i+0) (aux x) (aux y) (inv Gen.root) g (K0::X::Y::u::a::b::s::[]::[]::[]::[]::r)
    ⟨[],X::Y::u::a::b::s::[]::[]::[]::[]::r,rfl,rfl⟩
    ⟨[K0],Y::u::a::b::s::[]::[]::[]::[]::r,rfl,rfl⟩
    ⟨[K0,X],u::a::b::s::[]::[]::[]::[]::r,rfl,rfl⟩
    ⟨[K0,X,Y,u,a,b,s,[],[],[]],r,rfl,rfl⟩ l0 p q (Nat.zero_le d)
  have h1 := Start.twinOk (i:=0) (j:=7) (F:=fun U V => U::X::Y::u::a::b::s::V::[]::[]::[]::r)
    ⟨fun V => ⟨[],X::Y::u::a::b::s::V::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,X,Y,u,a,b,s],[]::[]::[]::r,rfl,fun _ => rfl⟩⟩
    (K0) (G0) (l0)
  have h2 := Signal.bumpOk h1b G0 (X::Y::u::a::b::s::K0::[]::[]::[]::r)
  have h3 := nodeOk (i:=2) (j:=3) (k:=11) (n:=i+1) (aux x) (inv (aux y)) (Gen.root) G0 (K1::X::Y::u::a::b::s::K0::[]::[]::[]::r)
    ⟨[],X::Y::u::a::b::s::K0::[]::[]::[]::r,rfl,rfl⟩
    ⟨[K1],Y::u::a::b::s::K0::[]::[]::[]::r,rfl,rfl⟩
    ⟨[K1,X],u::a::b::s::K0::[]::[]::[]::r,rfl,rfl⟩
    ⟨[K1,X,Y,u,a,b,s,K0,[],[]],r,rfl,rfl⟩ l1 p q (Nat.zero_le d)
  have h4 := Start.twinOk (i:=0) (j:=8) (F:=fun U V => U::X::Y::u::a::b::s::K0::V::[]::[]::r)
    ⟨fun V => ⟨[],X::Y::u::a::b::s::K0::V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,X,Y,u,a,b,s,K0],[]::[]::r,rfl,fun _ => rfl⟩⟩
    (K1) (G1) (l1)
  have h5 := Signal.bumpOk h2b G1 (X::Y::u::a::b::s::K0::K1::[]::[]::r)
  have h6 := nodeOk (i:=2) (j:=3) (k:=11) (n:=i+2) (inv (aux x)) (aux y) (Gen.root) G1 (K2::X::Y::u::a::b::s::K0::K1::[]::[]::r)
    ⟨[],X::Y::u::a::b::s::K0::K1::[]::[]::r,rfl,rfl⟩
    ⟨[K2],Y::u::a::b::s::K0::K1::[]::[]::r,rfl,rfl⟩
    ⟨[K2,X],u::a::b::s::K0::K1::[]::[]::r,rfl,rfl⟩
    ⟨[K2,X,Y,u,a,b,s,K0,K1,[]],r,rfl,rfl⟩ l2 p q (Nat.zero_le d)
  have h7 := Start.twinOk (i:=0) (j:=9) (F:=fun U V => U::X::Y::u::a::b::s::K0::K1::V::[]::r)
    ⟨fun V => ⟨[],X::Y::u::a::b::s::K0::K1::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,X,Y,u,a,b,s,K0,K1],[]::r,rfl,fun _ => rfl⟩⟩
    (K2) (G2) (l2)
  have h8 := Signal.bumpOk h3b G2 (X::Y::u::a::b::s::K0::K1::K2::[]::r)
  have h9 := nodeOk (i:=8) (j:=9) (k:=10) (n:=i+3) (aux i) (aux (i+1)) (aux (i+2)) G2 (K3::X::Y::u::a::b::s::K0::K1::K2::[]::r)
    ⟨[],X::Y::u::a::b::s::K0::K1::K2::[]::r,rfl,rfl⟩
    ⟨[K3,X,Y,u,a,b,s],K1::K2::[]::r,rfl,rfl⟩
    ⟨[K3,X,Y,u,a,b,s,K0],K2::[]::r,rfl,rfl⟩
    ⟨[K3,X,Y,u,a,b,s,K0,K1],[]::r,rfl,rfl⟩ l3 l0 l1 l2
  have h10 := clearAt [G3,K3,X,Y,u,a,b,s] (K0) (K1::K2::[]::r) (l0)
  have h11 := clearAt [G3,K3,X,Y,u,a,b,s,[]] (K1) (K2::[]::r) (l1)
  have h12 := clearAt [G3,K3,X,Y,u,a,b,s,[],[]] (K2) ([]::r) (l2)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12))))))))))))
#print axioms issueOk
end SatReview.Gen.Hist.VM.Tensor
