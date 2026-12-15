import Axes
namespace SatReview.Gen

-- n = extra + 1. Address bit zero is the anchor. The comparator,
-- constants and source result are pinned using four two-row forces.
structure Input where
  extra : Nat
  r : Nat
  limit : Nat
  maps : List MapData
  source : Source
  axes : Pairs

def Input.n (d : Input) := d.extra+1
def Input.w (d : Input) := d.n+2

def allocate (extra : Nat) : Build (Constants × Bus) (4*((extra+1)+1)) :=
  resetCost (
    seqB (steps (fun _ (acc : Bus) => seqB label fun x => done (x :: acc)) [] extra) fun bits =>
    seqB label fun z => seqB label fun o =>
    done (⟨z,o⟩,R :: bits.reverse)) (by
      rw [Nat.mul_succ 4 (extra+1),Nat.mul_succ 4 extra,Nat.add_assoc])

def price (n w r h m : Nat) :=
  4*(n+1)+(8+(8+(140*w+(8+(mapPrice w r*h+(84*m+(8+8*(r-1))))))))

def compile (d : Input) : Build Signals (price d.n d.w d.r d.maps.length d.source.length) :=
  seqB (allocate d.extra) fun inputs =>
  let p := inputs.fst
  let rank := inputs.snd
  let x := rank ++ [p.zero,p.zero]
  seqB (force (neg p.zero)) fun _ =>
  seqB (force p.one) fun _ =>
  seqB (plus p d.w x (number p d.w d.limit) true) fun comparison =>
  seqB (force (neg comparison.snd)) fun _ =>
  seqB (history p d.w d.r d.maps x) fun word =>
  seqB (checkSource p word d.source) fun ok =>
  seqB (force ok) fun _ =>
  scoring rank d.r d.axes

theorem mapExpand (w r h : Nat) : mapPrice w r*h =
    224*(h*(w*w)) + (20*(h*r) + 364*(h*w)) := by
  unfold mapPrice
  rw [Rank.addProduct,Rank.addProduct,Rank.reassoc 224 w w,Rank.reassoc 224 (w*w) h,
      Rank.reassoc 20 r h,Rank.reassoc 364 w h,Nat.mul_comm (w*w) h,Nat.mul_comm r h,Nat.mul_comm w h]

theorem priceOrder (u a b c d e f g i j k : Nat) :
    u+(g+(i+(a+(j+((b+(c+d))+(e+(k+f))))))) =
    (a+e+b+d)+(g+i+j+k)+c+f+u := by
  repeat rw [Nat.add_assoc]
  rw [Nat.add_left_comm i a,
      Nat.add_left_comm g a,
      Nat.add_left_comm u a,
      Nat.add_left_comm d e,
      Nat.add_left_comm c e,
      Nat.add_left_comm b e,
      Nat.add_left_comm j e,
      Nat.add_left_comm i e,
      Nat.add_left_comm g e,
      Nat.add_left_comm u e,
      Nat.add_left_comm j b,
      Nat.add_left_comm i b,
      Nat.add_left_comm g b,
      Nat.add_left_comm u b,
      Nat.add_left_comm c d,
      Nat.add_left_comm j d,
      Nat.add_left_comm i d,
      Nat.add_left_comm g d,
      Nat.add_left_comm u d,
      Nat.add_left_comm u g,
      Nat.add_left_comm u i,
      Nat.add_left_comm u j,
      Nat.add_left_comm c k,
      Nat.add_left_comm u k,
      Nat.add_left_comm u c,
      Nat.add_comm u f]

theorem inventory (n w r h m : Nat) :
    price n w r h m = ordinary n w m h r := by
  unfold price ordinary gates
  rw [mapExpand,priceOrder,Nat.mul_add 28 _ (13*(h*w)),Nat.mul_add 28 _ (8*(h*(w*w))),
      Nat.mul_add 28 (5*w) (3*m),← Rank.reassoc 28 5 w,← Rank.reassoc 28 3 m,
      ← Rank.reassoc 28 8 (h*(w*w)),← Rank.reassoc 28 13 (h*w)]

theorem logicalBound (d : Input) (i : Nat) : cost (compile d i).rows ≤
    ordinary d.n d.w d.source.length d.maps.length d.r := by
  rw [← inventory]
  exact (compile d i).checked

#print axioms mapExpand
#print axioms priceOrder
#print axioms inventory
#print axioms logicalBound
end SatReview.Gen

