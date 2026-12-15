import Logic
namespace SatReview.Gen

-- A caller supplies a finite declared formula, not a list of unbounded
-- variable IDs. The empty-variable case is handled directly in the paper.
def unpack {n : Nat} (g : CNF n) : Source :=
  g.map (fun c => c.map (fun x => (x.idx.val,x.sign)))

theorem sourceSize {n : Nat} (g : CNF n) : (unpack g).length = g.length := by
  induction g with
  | nil => rfl
  | cons _ cs ih => exact congrArg Nat.succ ih

def input {e : Nat} (g : CNF (e+1)) (r limit : Nat) (ms : List MapData)
    (axes : Pairs) : Input := ⟨e,r,limit,ms,unpack g,axes⟩

-- The cap applies even to arbitrary parameters. Width at most three,
-- valid histories, and valid sign matrices are prerequisites for the
-- separate correctness claim. No such claim is implicit in this type.
structure Accounted (d : Input) (m S : Nat) : Prop where
  triples : exactlyThree (formula d)
  width : Width (formula d)
  odd : ∃ k, (owners d).length = k+k+1
  total : (owners d).length =
    6*(record d).rows.length + (record d).value.length + sigma (record d).value
  optional : sigma (record d).value = 0 ∨ sigma (record d).value = 1
  noSpare : count (spares (record d).value) = 0
  actual : count (owners d) = cost (record d).rows
  cap : count (owners d) ≤ ordinary d.n d.w m d.maps.length d.r
  ceiling : count (owners d) ≤ 876*((d.maps.length+1)*(S*S))
  combined : count (owners d) + deviation d.maps.length d.r ≤
    1260*((d.maps.length+1)*(S*(S*S)))

theorem physicalInventory {e : Nat} (g : CNF (e+1)) (r limit : Nat)
    (ms : List MapData) (axes : Pairs) (S : Nat) (hw : (e+1)+2 ≤ S)
    (hm : g.length ≤ S) (hr : r ≤ S) :
    Accounted (input g r limit ms axes) g.length S := by
  let d := input g r limit ms axes
  have eq : d.source.length = g.length := sourceSize g
  have m : d.source.length ≤ S := by rw [eq]; exact hm
  have cap := ordinaryPhysical d
  rw [eq] at cap
  exact ⟨compiledThree d,compiledWidth d,oddWidth d,totalPositions d,
    spareChoice _,sparesCount _,measured d,cap,ordinaryCeiling d S hw m hr,
    budgetWithTreeAllowance d S hw m hr⟩

#print axioms sourceSize
#print axioms physicalInventory
end SatReview.Gen

