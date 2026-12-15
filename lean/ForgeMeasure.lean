import ForgeIntegrated
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
-- Count positions while saving each key. Two scan markers per position.
def measureOne := fetch 11 2 ;; parkKey ;; put 10 false ;; put 13 true ;; put 13 true
def measuring (a u m e s : Bits) (r : Bank) := table [] [] [] a u [] m e [] (s::r)

theorem oneCount {d : Nat} (a b u m e s : Bits) (r : Bank) (h : b.length ≤ d) :
    Walk d 11 measureOne 1
      (measuring a u m (token b e) s r)
      (measuring a (token b u) (false::m) e (true::true::s) r) := by
  have p := loadKey [] b a u [] m e [] (s::r) h
  have q := parkKeyOk [] b a u [] m e [] (s::r) h
  let z : Bank := [[],[],[],[],a,token b u,[],[],[],[]]
  let w := z++[false::m,e,[]]
  have k := write d z m (e::[]::s::r) false
  have f := write d w s r true
  have j := write d w (true::s) r true
  exact once [[],[],[],[],a,u,[],[],[],[],m] (packetWord b e) ([]::s::r)
    (p.next (q.next (k.next (f.next j))))

theorem countKeys {n d : Nat} (es : List (Entry n)) (h : keysFit es d)
    (a u m s : Bits) (r : Bank) :
    Walk d 11 measureOne es.length (measuring a u m (keyData es) s r)
      (measuring a (keyTemp es u) (tally es.length ++ m) [false]
        (markers (2*es.length) s) r) := by
  induction es generalizing u m s with
  | nil => exact Walk.nil _ _ _ _
  | cons x xs ih =>
    let b := binary (key x.fst)
    have v := Nat.le_trans (binSize _) (Nat.le_of_lt (h x (List.Mem.head _)))
    have k := oneCount a b u m (keyData xs) s r v
    have w := ih (fun y e => h y (List.Mem.tail _ e)) (token b u) (false::m) (true::true::s)
    rw [markersSucc,markersSucc] at w
    have f (i : Nat) : tally i ++ (false::m) = tally (i+1) ++ m := by
      induction i with
      | zero => rfl
      | succ _ z => exact congrArg (List.cons false) z
    rw [f] at w
    rw [List.length_cons,Nat.mul_succ]
    have j := k.append w
    rw [Nat.add_comm 1 xs.length] at j
    exact j
#print axioms oneCount
#print axioms countKeys
end SatReview.Gen.Hist.VM.Forge
