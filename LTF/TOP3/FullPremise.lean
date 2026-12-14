import LTF.TOP3.FullOnly

/-! Read the actual hypothesis on the pre-installation assignment.
Only the input edge here is a raw edge. Both positive matrix
instances and the two membership signs use the same table. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


theorem fullAgainst (l : le (S (S (num 0))) H) (tbl : Certified c g p v d)
    (logic : Legal c g p v hi) (ok : WF a) (low : lt (precondition a) d)
    (body : ∀ u : Assign c g p d, A.holds u.arg u.col → (verdict c g p v hi a).pos u)
    (source : Env.At d b w.arg (input a) a₀)
    (left : Evaluated (finite g p) raw A w.col a₀ w.arg x y)
    (right : Evaluated (finite g p) raw A w.col a₀ w.arg x z)
    (diff : (oppositeAt (contains g p)).holds (y,z) w.col)
    (step : Point.Step (num 18) w u)
    (total : (verdict c g p v hi (precondition a)).pos w) : False := by
  have oc := Env.Good.ok w.valid source
  have ox := (restrictedRows g p).member oc left.1
  obtain ⟨e,f,off,atX⟩ := Env.install (finite g p) w.valid (varLow low) ox
  let v₁ : Assign c g p d := ⟨w.col,w.time,e,w.bound,w.src,w.front,f⟩
  have h : Alt (num 0) w v₁ := ⟨rfl,rfl,off⟩
  have t := (off _ (indices a).second _).mp source
  have hit := fullEdge (w := v₁) tbl hi (argL (subLow low)) atX t left.1
  have two := compareAnswers (hi := l) (E := contains g p)
    (A := (verdict c g p v hi a).pos) body left right h atX diff
  obtain ⟨o,e,k⟩ := ((Env.edit (finite g p) d).changes c.series (num 0)).lift step trivial h
  obtain ⟨r,q,j⟩ := Frame.parts (i := 17) (j := 1) e
  rw [numeral 16] at q
  have no := (verdict c g p v hi _).reject.abstracted
    (fullCollision tbl logic l ok (argR (subLow low))) q two
  have bad := (logic.imp (subLow low)).block j
    ((verdict c g p v hi _).pos.stable q hit) no
  exact logic.allClash low k ((verdict c g p v hi _).pos.stable step total) bad

#print axioms fullAgainst
end LTF.TOP3.Command.Heredity.Expiry