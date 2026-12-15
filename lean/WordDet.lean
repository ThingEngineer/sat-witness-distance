import Functional
namespace SatReview.Gen.Hist
open Names
variable {S : Zone} {i : Nat} {p : Constants} {x y c : Wire} {u v : Bus}

theorem fullDet (h : Free S true i) (a : InScope S i x) (b : InScope S i y)
    (d : InScope S i c) : Det S i (full x y c) := by
  unfold full
  apply bindDet (binaryDet h xor2 a b)
  intro j ij t ht
  apply bindDet (binaryDet (h.up ij) xor2 ht (raiseScope d ij))
  intro k jk s hs
  have ik := Nat.le_trans ij jk
  apply bindDet (binaryDet (h.up ik) and2 (raiseScope a ik) (raiseScope b ik))
  intro l kl z hz
  have jl := Nat.le_trans jk kl
  have il := Nat.le_trans ij jl
  apply bindDet (binaryDet (h.up il) and2 (raiseScope ht jl) (raiseScope d il))
  intro m lm w hw
  apply bindDet (binaryDet (h.up (Nat.le_trans il lm)) or2 (raiseScope hz lm) hw)
  intro n mn carryBit hc
  exact pureDet ⟨raiseScope hs (Nat.le_trans kl (Nat.le_trans lm mn)),hc⟩

theorem muxDet (h : Free S true i) (d : InScope S i c)
    (a : InScope S i x) (b : InScope S i y) : Det S i (muxBit c x y) := by
  unfold muxBit
  apply bindDet (binaryDet h and2 d a)
  intro j ij s hs
  apply bindDet (binaryDet (h.up ij) and2 (x:=neg c) (raiseScope d ij) (raiseScope b ij))
  intro k jk t ht
  exact binaryDet (h.up (Nat.le_trans ij jk)) or2 (raiseScope hs jk) ht

theorem plusDet (h : Free S true i) (hp : InScope S i p) (w : Nat)
    (a : InScope S i u) (b : InScope S i v) (sub : Bool) : Det S i (plus p w u v sub) := by
  unfold plus
  apply bindDet
  · apply stepDet
    · refine ⟨True.intro,?_⟩
      cases sub
      · exact hp.left
      · exact hp.right
    · intro n j ij acc ha
      unfold adderStep
      apply bindDet (fullDet (h.up ij) (raiseScope (inside a n hp.left) ij)
        (flipScope (raiseScope (inside b n hp.left) ij) sub) (c:=acc.snd) ha.right)
      intro k jk sc hs
      exact pureDet ⟨⟨hs.left,raiseScope (x:=acc.fst) ha.left jk⟩,hs.right⟩
  · intro j _ sc hs
    exact pureDet ⟨reversed (xs:=sc.fst) hs.left,hs.right⟩

theorem chooseDet (h : Free S true i) (hp : InScope S i p) (w : Nat)
    (d : InScope S i c) (a : InScope S i u) (b : InScope S i v) :
    Det S i (choose p w c u v) := by
  unfold choose
  apply bindDet
  · apply stepDet
    · exact True.intro
    intro n j ij acc ha
    apply bindDet (muxDet (h.up ij) (raiseScope d ij)
      (raiseScope (inside a n hp.left) ij) (raiseScope (inside b n hp.left) ij))
    intro k jk z hz
    exact pureDet ⟨hz,raiseScope ha jk⟩
  · intro j _ xs hx
    exact pureDet (reversed hx)

theorem divideDet (h : Free S true i) (hp : InScope S i p) (w b : Nat)
    (a : InScope S i u) : Det S i (divide p w b u) := by
  unfold divide
  apply stepDet
  · exact ⟨True.intro,numberScope hp w 0⟩
  intro n j ij qr ha
  let xs := (u.reverse.take w).getD n p.zero :: qr.snd.take (w-1)
  have hx : InScope S j xs := ⟨raiseScope (inside (taking (reversed a) w) n hp.left) ij,
    taking (xs:=qr.snd) ha.right _⟩
  unfold divStep
  apply resetDet
  apply bindDet (plusDet (h.up ij) (raiseScope hp ij) w hx
    (numberScope (raiseScope hp ij) w b) true)
  intro k jk t ht
  have ik := Nat.le_trans ij jk
  apply bindDet (chooseDet (h.up ik) (raiseScope hp ik) w
    (c:=t.snd) ht.right (u:=t.fst) ht.left (raiseScope hx jk))
  intro l kl rem hr
  exact pureDet ⟨⟨raiseScope (x:=t.snd) ht.right kl,
    raiseScope (x:=qr.fst) ha.left (Nat.le_trans jk kl)⟩,hr⟩

theorem tailDet (h : Free S true i) (hp : InScope S i p) (w qb qt : Nat)
    (a : InScope S i u) (b : InScope S i v) : Det S i (tailSelect p w qb qt u v) := by
  unfold tailSelect
  apply resetDet
  apply bindDet (plusDet h hp w a (numberScope hp w qb) true)
  intro j ij d hd
  apply bindDet (plusDet (h.up ij) (raiseScope hp ij) w (u:=d.fst) hd.left
    (numberScope (raiseScope hp ij) w qt) false)
  intro k jk t ht
  have ik := Nat.le_trans ij jk
  exact chooseDet (h.up ik) (raiseScope hp ik) w (raiseScope (x:=d.snd) hd.right jk)
    (u:=t.fst) ht.left (raiseScope b ik)

theorem checkDet (h : Free S true i) (hp : InScope S i p) (a : InScope S i u)
    (f : Source) : Det S i (checkSource p u f) := by
  unfold checkSource
  apply stepDet hp.right
  intro n j ij acc ha
  let lits := (f.getD n []).map (fun l => flipIf (u.getD l.fst p.zero) (!l.snd))
  have hl : InScope S j lits := raiseScope (i:=i) (x:=lits)
    (everyMap (g:=sees (Under S i)) (everyTrue (f.getD n []))
      (fun l => flipIf (u.getD l.fst p.zero) (!l.snd))
      (fun l _ => flipScope (inside a l.fst hp.left) _)) ij
  have hx := inside hl 0 (d:=p.zero) (raiseScope (x:=p.zero) hp.left ij)
  have hy := inside hl 1 hx
  have hz := inside hl 2 hy
  unfold clauseStep
  apply bindDet (binaryDet (h.up ij) or2 hx hy)
  intro k jk x ex
  have ik := Nat.le_trans ij jk
  apply bindDet (binaryDet (h.up ik) or2 ex (raiseScope hz jk))
  intro l kl y ey
  exact binaryDet (h.up (Nat.le_trans ik kl)) and2 (raiseScope ha (Nat.le_trans jk kl)) ey
#print axioms fullDet
#print axioms muxDet
#print axioms plusDet
#print axioms chooseDet
#print axioms divideDet
#print axioms tailDet
#print axioms checkDet
end SatReview.Gen.Hist
