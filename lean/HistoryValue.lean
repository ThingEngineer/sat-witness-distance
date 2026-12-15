import Restore
namespace SatReview.Gen.Hist
open Names
variable {p : Constants} {a : Env} {x : Bus} {ms : List MapData} {r w n k i : Nat}

def loop {c : Nat} (run : MapData → Bus → Build Bus c) (ms : List MapData) (x : Bus) (t : Nat) :=
  steps (fun j => run (ms.getD j ⟨0,[]⟩)) x t

theorem loopSplit {c : Nat} (run : MapData → Bus → Build Bus c) (m : MapData) (ms : List MapData)
    (x : Bus) (i t : Nat) :
    let first := run m x i
    let rest := loop run ms first.value t first.next
    let all := loop run (m :: ms) x (t+1) i
    all.next = rest.next ∧ all.value = rest.value ∧ all.rows = first.rows ++ rest.rows := by
  let first := run m x i
  induction t with
  | zero =>
    have nil (rs : Rows) : rs ++ [] = rs := by
      induction rs with
      | nil => rfl
      | cons c cs ih => exact congrArg (fun z => c :: z) ih
    exact ⟨rfl,rfl,(nil first.rows).symm⟩
  | succ t ih =>
    let u := loop run (m :: ms) x (t+1) i
    let v := loop run ms first.value t first.next
    let f := run (ms.getD t ⟨0,[]⟩)
    have en : u.next = v.next := ih.left
    have ev : u.value = v.value := ih.right.left
    have er : u.rows = first.rows ++ v.rows := ih.right.right
    have eq : f u.value u.next = f v.value v.next := by rw [en,ev]
    have e : u.rows ++ (f u.value u.next).rows =
        first.rows ++ (v.rows ++ (f v.value v.next).rows) := by rw [er,eq,push]
    exact ⟨congrArg Batch.next eq,congrArg Batch.value eq,e⟩

theorem restoreGrows (p : Constants) (w r : Nat) (m : MapData) (x : Bus) (i : Nat)
    (pos : 0 < i) : i ≤ (restore p w r m x i).next := by
  let d := divide p w m.kept.length x i
  let s := selection r m.kept d.next
  let u := lookup p r d.value.snd m.kept d.next
  let body := u.value ++ d.value.fst.take (w-r)
  let e := plus p w x (number p w (m.q*m.kept.length)) true u.next
  let f := plus p w e.value.fst (number p w (m.q*2^r)) false e.next
  have d0 : i ≤ d.next := divideGrows _ _ _ _ _
  have d1 : d.next ≤ s.next := (selectionLaw r d.next m.kept (Nat.lt_of_lt_of_le pos d0)).grows
  have d2 : s.next ≤ u.next :=
    Nat.le.intro (portsNext p d.value.snd s.value.fst s.value.snd s.next r).symm
  have d3 : u.next ≤ e.next := Nat.le.intro (plusNext p w x
    (number p w (m.q*m.kept.length)) true u.next).symm
  have d4 : e.next ≤ f.next := Nat.le.intro (plusNext p w e.value.fst
    (number p w (m.q*2^r)) false e.next).symm
  have d5 : f.next ≤ (choose p w e.value.snd f.value.fst body f.next).next :=
    Nat.le.intro (chooseNext _ _ _ _ _ _).symm
  exact Nat.le_trans d0 (Nat.le_trans d1 (Nat.le_trans d2 (Nat.le_trans d3 (Nat.le_trans d4 d5))))

theorem historyValue (h : Chain r ms n k) (pos : 0 < i) (pins : Pins p a)
    (width : r < w) (fit : k < 2^w) (len : x.length = w) (hj : unsigned a x < n)
    (ok : valid a (history p w r ms x i).rows) :
    (history p w r ms x i).value.length = w ∧
    unsigned a (history p w r ms x i).value = rebuild r ms (unsigned a x) := by
  induction h generalizing i x with
  | start => exact ⟨len,rfl⟩
  | @push ms m n q k s rest ih =>
    let u := restore p w r m x i
    let v := history p w r ms u.value u.next
    let res := history p w r (m :: ms) x i
    have eq := loopSplit (restore p w r) m ms x i ms.length
    have er : res.rows = u.rows ++ v.rows := eq.right.right
    have ev : res.value = v.value := eq.right.left
    have aok : valid a res.rows := ok
    rw [er] at aok
    have parts := (joinValid a _ _).mp aok
    have f := restoreValue s pos pins width (Nat.lt_of_le_of_lt (chainBound rest) fit) len hj parts.left
    have val : unsigned a u.value = phi r m (unsigned a x) := f.right
    have lt : unsigned a u.value < q := by rw [val]; exact stepBound s hj
    have t := ih (Nat.lt_of_lt_of_le pos (restoreGrows p w r m x i pos)) fit f.left lt parts.right
    have out : unsigned a v.value = rebuild r ms (unsigned a u.value) := t.right
    rw [val] at out
    exact ⟨(congrArg List.length ev).trans t.left,(congrArg (unsigned a) ev).trans out⟩
#print axioms loopSplit
#print axioms restoreGrows
#print axioms historyValue
end SatReview.Gen.Hist
