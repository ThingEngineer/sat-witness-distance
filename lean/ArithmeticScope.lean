import Run
namespace SatReview.Gen.Names
variable {S : Zone} {i : Nat} {p : Constants} {x y c : Wire} {u v : Bus}

theorem numberScope (h : InScope S i p) (w n : Nat) :
    InScope S i (number p w n) := by
  apply everyMap (g:=sees (Under S i)) (everyTrue (List.range w))
    (fun j => if digit n j then p.one else p.zero)
  intro j _
  cases digit n j
  · exact h.left
  · exact h.right

theorem fullRun (h : Free S true i) (a : InScope S i x) (b : InScope S i y)
    (d : InScope S i c) : Run S i (full x y c) := by
  unfold full
  apply bindRun (binaryRun h xor2 a b)
  intro j ij t ht
  apply bindRun (binaryRun (h.up ij) xor2 ht (raiseScope d ij))
  intro k jk s hs
  have ik := Nat.le_trans ij jk
  apply bindRun (binaryRun (h.up ik) and2 (raiseScope a ik) (raiseScope b ik))
  intro l kl z hz
  have jl := Nat.le_trans jk kl
  have il := Nat.le_trans ij jl
  apply bindRun (binaryRun (h.up il) and2 (raiseScope ht jl) (raiseScope d il))
  intro m lm w hw
  apply bindRun (binaryRun (h.up (Nat.le_trans il lm)) or2 (raiseScope hz lm) hw)
  intro n mn carryBit hc
  exact pureRun ⟨raiseScope hs (Nat.le_trans kl (Nat.le_trans lm mn)),hc⟩

theorem muxRun (h : Free S true i) (d : InScope S i c)
    (a : InScope S i x) (b : InScope S i y) : Run S i (muxBit c x y) := by
  unfold muxBit
  apply bindRun (binaryRun h and2 d a)
  intro j ij s hs
  apply bindRun (binaryRun (h.up ij) and2 (x:=neg c) (raiseScope d ij) (raiseScope b ij))
  intro k jk t ht
  exact binaryRun (h.up (Nat.le_trans ij jk)) or2 (raiseScope hs jk) ht

theorem plusRun (h : Free S true i) (hp : InScope S i p) (w : Nat)
    (a : InScope S i u) (b : InScope S i v) (sub : Bool) : Run S i (plus p w u v sub) := by
  unfold plus
  apply bindRun
  · apply stepRun
    · refine ⟨True.intro,?_⟩
      cases sub
      · exact hp.left
      · exact hp.right
    · intro n j ij acc ha
      unfold adderStep
      apply bindRun (fullRun (h.up ij) (raiseScope (inside a n hp.left) ij)
        (flipScope (raiseScope (inside b n hp.left) ij) sub) (c:=acc.snd) ha.right)
      intro k jk sc hs
      exact pureRun ⟨⟨hs.left,raiseScope (x:=acc.fst) ha.left jk⟩,hs.right⟩
  · intro j _ sc hs
    exact pureRun ⟨reversed (xs:=sc.fst) hs.left,hs.right⟩

theorem chooseRun (h : Free S true i) (hp : InScope S i p) (w : Nat)
    (d : InScope S i c) (a : InScope S i u) (b : InScope S i v) :
    Run S i (choose p w c u v) := by
  unfold choose
  apply bindRun
  · apply stepRun
    · exact True.intro
    intro n j ij acc ha
    apply bindRun (muxRun (h.up ij) (raiseScope d ij)
      (raiseScope (inside a n hp.left) ij) (raiseScope (inside b n hp.left) ij))
    intro k jk z hz
    exact pureRun ⟨hz,raiseScope ha jk⟩
  · intro j _ xs hx
    exact pureRun (reversed hx)

theorem divideRun (h : Free S true i) (hp : InScope S i p) (w b : Nat)
    (a : InScope S i u) : Run S i (divide p w b u) := by
  unfold divide
  apply stepRun
  · exact ⟨True.intro,numberScope hp w 0⟩
  intro n j ij qr ha
  let xs := (u.reverse.take w).getD n p.zero :: qr.snd.take (w-1)
  have hx : InScope S j xs := ⟨raiseScope (inside (taking (reversed a) w) n hp.left) ij,
    taking (xs:=qr.snd) ha.right _⟩
  unfold divStep
  apply resetRun
  apply bindRun (plusRun (h.up ij) (raiseScope hp ij) w hx
    (numberScope (raiseScope hp ij) w b) true)
  intro k jk t ht
  have ik := Nat.le_trans ij jk
  apply bindRun (chooseRun (h.up ik) (raiseScope hp ik) w
    (c:=t.snd) ht.right (u:=t.fst) ht.left (raiseScope hx jk))
  intro l kl rem hr
  exact pureRun ⟨⟨raiseScope (x:=t.snd) ht.right kl,
    raiseScope (x:=qr.fst) ha.left (Nat.le_trans jk kl)⟩,hr⟩

theorem tailRun (h : Free S true i) (hp : InScope S i p) (w qb qt : Nat)
    (a : InScope S i u) (b : InScope S i v) : Run S i (tailSelect p w qb qt u v) := by
  unfold tailSelect
  apply resetRun
  apply bindRun (plusRun h hp w a (numberScope hp w qb) true)
  intro j ij d hd
  apply bindRun (plusRun (h.up ij) (raiseScope hp ij) w (u:=d.fst) hd.left
    (numberScope (raiseScope hp ij) w qt) false)
  intro k jk t ht
  have ik := Nat.le_trans ij jk
  exact chooseRun (h.up ik) (raiseScope hp ik) w (raiseScope (x:=d.snd) hd.right jk)
    (u:=t.fst) ht.left (raiseScope b ik)

theorem checkRun (h : Free S true i) (hp : InScope S i p) (a : InScope S i u)
    (f : Source) : Run S i (checkSource p u f) := by
  unfold checkSource
  apply stepRun hp.right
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
  apply bindRun (binaryRun (h.up ij) or2 hx hy)
  intro k jk x ex
  have ik := Nat.le_trans ij jk
  apply bindRun (binaryRun (h.up ik) or2 ex (raiseScope hz jk))
  intro l kl y ey
  exact binaryRun (h.up (Nat.le_trans ik kl)) and2 (raiseScope ha (Nat.le_trans jk kl)) ey

theorem allocateRun (h : Free S true i) (e : Nat) : Run S i (allocate e) := by
  unfold allocate
  apply resetRun
  apply bindRun
  · apply stepRun
    · exact True.intro
    intro _ j ij xs hx
    apply bindRun (labelRun (h.up ij))
    intro k jk x a
    exact pureRun ⟨a,raiseScope hx jk⟩
  · intro j ij xs hx
    apply bindRun (labelRun (h.up ij))
    intro k jk z hz
    apply bindRun (labelRun (h.up (Nat.le_trans ij jk)))
    intro l kl o ho
    have jl := Nat.le_trans jk kl
    exact pureRun ⟨⟨raiseScope hz kl,ho⟩,raiseScope h.anchor (Nat.le_trans ij jl),
      reversed (raiseScope hx jl)⟩
#print axioms numberScope
#print axioms fullRun
#print axioms muxRun
#print axioms plusRun
#print axioms chooseRun
#print axioms divideRun
#print axioms tailRun
#print axioms checkRun
#print axioms allocateRun
end SatReview.Gen.Names
