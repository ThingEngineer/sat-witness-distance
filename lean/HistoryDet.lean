import WordDet
namespace SatReview.Gen.Hist
open Names
variable {p : Constants} {x : Bus} {i r w n k : Nat} {ms : List MapData}

theorem lookupDet (pos : 0 < i) (hp : InScope allNames i p)
    (hx : InScope allNames i x) (r : Nat) (d : List Nat) :
    Det allNames i (lookup p r x d) := by
  have scope : Run allNames i (lookup p r x d) := by
    unfold lookup after
    apply resetRun
    apply bindRun (selectionRun (available pos false) r d)
    intro j ij io hi
    apply bindRun (portsRun ((available pos true).up ij) (raiseScope hp ij)
      (raiseScope hx ij) (u:=io.fst) hi.left (v:=io.snd) hi.right r)
    intro k _ rev hr
    exact pureRun (reversed hr)
  have wire : wired p x r i := fun j _ => (inside hx j (d:=p.zero) hp.left).left
  refine ⟨scope,?_,lookupUnique p x r i d pos wire⟩
  intro a
  have q := addrEncoding a p r x
  exact lookupExtend _ _ _ _ _ _ pos wire a q.left q.right

theorem restoreDet (pos : 0 < i) (hp : InScope allNames i p) (hx : InScope allNames i x)
    (w r : Nat) (m : MapData) : Det allNames i (restore p w r m x) := by
  unfold restore
  have h := available pos true
  apply bindDet (divideDet h hp w m.kept.length hx)
  intro j ij qr hq
  apply bindDet (lookupDet (Nat.lt_of_lt_of_le pos ij) (raiseScope hp ij)
    (x:=qr.snd) hq.right r m.kept)
  intro k jk low hl
  have ik := Nat.le_trans ij jk
  exact tailDet (h.up ik) (raiseScope hp ik) _ _ _ (raiseScope hx ik)
    (app hl (taking (raiseScope (x:=qr.fst) hq.left jk) _))

theorem historyDet (pos : 0 < i) (hp : InScope allNames i p)
    (hx : InScope allNames i x) (w r : Nat) (ms : List MapData) :
    Det allNames i (history p w r ms x) := by
  unfold history
  apply stepDet hx
  intro _ j ij y hy
  exact restoreDet (Nat.lt_of_lt_of_le pos ij) (raiseScope hp ij) hy _ _ _

theorem keepPins {a b : Env} (hp : InScope allNames i p)
    (h : preserve a b i) (pins : Pins p a) : Pins p b :=
  ⟨(oldWire _ _ _ h p.zero hp.left.left).trans pins.left,
    (oldWire _ _ _ h p.one hp.right.left).trans pins.right⟩

-- The extension is unique up to the next unused index. The specification
-- atRank follows old coordinates forward through deletion, independently.
theorem historyCorrespondence (h : Chain r ms n k) (pos : 0 < i)
    (hp : InScope allNames i p) (hx : InScope allNames i x)
    (width : r < w) (fit : k < 2^w) (len : x.length = w)
    (a : Env) (pins : Pins p a) (hj : unsigned a x < n) :
    let c := history p w r ms x i
    ∃ b, preserve a b i ∧ valid b c.rows ∧
      (∀ u, preserve a u i → valid u c.rows → preserve b u c.next) ∧
      c.value.length = w ∧
      unsigned b c.value = rebuild r ms (unsigned a x) ∧
      (∀ v, unsigned b c.value = v ↔ atRank r ms k (unsigned a x) v) := by
  have d := historyDet pos hp hx w r ms
  cases d.existsFor a with
  | intro b e =>
    have eq := stableWord hx e.left
    have t := historyValue h pos (keepPins hp e.left pins) width fit len
      (by rw [eq];exact hj) e.right
    rw [eq] at t
    refine ⟨b,e.left,e.right,?_,t.left,t.right,?_⟩
    · intro u same ok
      exact d.unique b u e.right ok (fun j hj => (same j hj).trans (e.left j hj).symm)
    · intro v
      rw [t.right]
      exact ⟨fun f => (atRankIff h _ _).mpr ⟨hj,f⟩,fun f => ((atRankIff h _ _).mp f).right⟩
#print axioms lookupDet
#print axioms restoreDet
#print axioms historyDet
#print axioms keepPins
#print axioms historyCorrespondence
end SatReview.Gen.Hist
