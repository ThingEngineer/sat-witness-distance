import QueryPorts
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def measure : Listing :=
  [.take 0 4 1 2,.put 7 false 3,.put 7 true 3,.put 8 false 0]
def measuredBank (x b s : Bits) (a : Nat) (r : Bank) : Bank :=
  x::[]::[]::b::[]::[]::[]::s::tally a::r

theorem measureRun (x b s : Bits) (a : Nat) (r : Bank) :
    Runs measure (measuredBank x b s a r) (3*x.length+1)
      (measuredBank [] b (rev x s) (a+x.length) r) := by
  have u : At measure 0 (.take 0 4 1 2) := rfl
  induction x generalizing s a with
  | nil => exact take0 u [] _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length),Nat.add_assoc,
      Nat.add_succ a x.length,← Nat.succ_add a x.length]
    have z := take0 u (v::x) ([]::[]::b::[]::[]::[]::s::tally a::r)
    have w := push8 (show At measure 3 (.put 8 false 0) from rfl)
      x [] [] b [] [] [] (v::s) (tally a) r
    cases v with
    | false => exact ((z.join (push7 (show At measure 1 (.put 7 false 3)
        from rfl) _ _ _ _ _ _ _ _ _)).join w).join (ih _ (a+1))
    | true => exact ((z.join (push7 (show At measure 2 (.put 7 true 3)
        from rfl) _ _ _ _ _ _ _ _ _)).join w).join (ih _ (a+1))

def encodeRows := connect serializeCode (connect (transfer 6 0) measure)
def encodeTime (s : Nat) := serialTime s + (2*s+1+(3*s+1))

theorem encodeRun {n : Nat} (g : CNF n) (h : trueTriples g) (b : Bits) (r : Bank) :
    let x := putCNF g []
    Runs encodeRows (inlet (rowsOf g) b ([]::r)) (encodeTime x.length)
      (measuredBank [] b (rev x []) x.length r) := by
  let x := putCNF g []
  have a := transferRun (i:=6) (j:=0) (fun X Y => Y::[]::[]::b::[]::[]::X::[]::[]::r)
    (fun Y => ⟨[Y,[],[],b,[],[]],[]::[]::r,rfl,fun _ => rfl⟩)
    (fun X => ⟨[],[]::[]::b::[]::[]::X::[]::[]::r,rfl,fun _ => rfl⟩) (rev x []) []
  rw [undo,revLen,List.length_nil,Nat.add_zero] at a
  have v := measureRun x b [] 0 r
  rw [Nat.zero_add] at v
  exact (serializeRun g h b ([]::r)).thenRun (a.thenRun v)
#print axioms measureRun
#print axioms encodeRun
end SatReview.Gen.Hist.VM.Query
