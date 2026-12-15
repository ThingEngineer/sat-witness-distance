import ForgeGroupScan
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def keyPass := scanKeys ;; orient ;; groupCode ;; increment 12
def rowState (es : List (Entry n)) (j : Nat) (s t m : Bits) (r : Bank) :=
  desk [] t (m::keyData es::binary j::s::r)

theorem perKey {n d : Nat} (l : n ≤ d) (es : List (Entry n)) (j : Nat)
    (o : inOrder es 0) (h : keysFit es d) (k : es.length ≤ d) (v : j ≤ d)
    (s t m : Bits) (r : Bank) :
    Walk d 13 keyPass 1 (rowState es j (true::s) t m r)
      (rowState es (j+1) s (back (internal (selectKey j es [])) t) m r) := by
  let g := selectKey j es []
  let a := m::keyData es::binary j::s::r
  let z := back (internal g) t
  have p := scanKeysOk l es j o h k v t m (s::r)
  have u : g.length ≤ d := Nat.le_trans (sizeSelected j es []) k
  have q := orientOk l g u t a
  have w := internalOk l g u t a
  have e := incrementOk v [[],[],[],[],[],[],[],[],[],z,m,keyData es] (s::r)
  exact once [[],[],[],[],[],[],[],[],[],t,m,keyData es,binary j] s r
    (p.next (q.next (w.next e)))

def markers : Nat → Bits → Bits
  | 0,t => t
  | k+1,t => true::markers k t

theorem markersSucc (k : Nat) (t : Bits) :
    markers k (true::t) = markers (k+1) t := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (List.cons true) ih
theorem markersLen (k : Nat) (t : Bits) :
    (markers k t).length = k+t.length := by
  induction k with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih => rw [markers,List.length_cons,ih,Nat.succ_add]
#print axioms perKey
#print axioms markersSucc
#print axioms markersLen
end SatReview.Gen.Hist.VM.Forge
