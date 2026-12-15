import DirectSearch
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
variable {n : Nat}

theorem evaluates (g : CNF n) (w : Width g) (i : Nat) :
    test (putCNF g []) (word n i) = eval (asBit i) g := by
  have h := onFormula g (word n i) [] (serializeLength n _)
  unfold Accept at h
  rw [formulaLocal g (readBit (word n i)) (asBit i) (serializeRead n _)] at h
  have e : test (putCNF g []) (word n i) = true ↔ eval (asBit i) g = true :=
    ⟨fun a => (h.mp a).right,fun a => h.mpr ⟨w,a⟩⟩
  cases p : test (putCNF g []) (word n i) <;> cases q : eval (asBit i) g <;> rw [p,q] at e
  · cases e.mpr rfl
  · cases e.mp rfl

def decodeRank (n : Nat) : Option Nat → Option (Word n)
  | none => none
  | some i => some (restrict n (asBit i))

theorem answerRank (i n : Nat) (b : Bits) :
    asReply b (decodeRank n (some i)) = .hit (word n i) := by
  apply congrArg Reply.hit
  apply serialEq
  intro s l
  unfold extend
  rw [dif_pos l]
  rfl

theorem huntExact (g : CNF n) (w : Width g) (b : Bits) (t : Nat) :
    hunt (putCNF g []) n b t =
      asReply b (decodeRank n (SatReview.Gen.Hist.scan g 0 [] t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hunt,evaluates g w,SatReview.Gen.Hist.scan,rebuild]
    cases p : eval (asBit t) g with
    | true => rw [if_pos rfl,if_pos rfl,answerRank]
    | false => rw [if_neg (by decide),if_neg (by decide),ih]

theorem recoverExact (g : CNF (n+1)) (w : Width g) (b : Bits) :
    recover (putCNF g []) b = asReply b (Walsh.direct g) := by
  have l : leading (putCNF g []) = n+1 := leadingUnary _ _
  rw [recover,l,huntExact g w]
  unfold Walsh.direct extract input
  dsimp only
  cases SatReview.Gen.Hist.scan g 0 [] (2^(n+1)) <;> rfl

theorem answers (q : Chance) : DirectAnswers q answer :=
  fun _ _ _ _ g w _ _ z => recoverExact g w z
#print axioms evaluates
#print axioms answerRank
#print axioms huntExact
#print axioms recoverExact
#print axioms answers
end SatReview.Gen.Hist.VM.Direct
