import LTF.TOP3.UniqueBody

/-! Replacement uses the positive premise at the assignment before
installing the image name. A genuine input edge suffices at this
point, even when the final membership test also accepts equivalent
representatives. -/
namespace LTF.TOP3.Command.Heredity.Unique
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look Relation Trace)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k x y z n m r l H d a : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {raw : M → M → M → Prop}
  {R : Rows P raw} {K : Look P raw} {J : Scale L R K m}
  {w u v o : Point L (Env.slots p d)}
  {A B D : Test (Point.frame L (Env.slots p d))}
  {f : M → Sign (Point.frame L (Env.slots p d))}

open Expiry (Evaluated)
variable {B₀ : Prefix (Env.slots p d) r} {c : M}

def EdgeRead (p : Env.Finite P b) (raw : M → M → M → Prop)
    (f : M → Sign (Point.frame L (Env.slots p d))) (a : M) :=
  ∀ (u : Point L (Env.slots p d)) (x z : M), Env.At d b u.arg (num 0) x →
    Env.At d b u.arg (input a) z → raw (u.col (num 0)) x z →
    (f (Names.holds (num 0) (input a))).pos u

theorem againstPremise
    (lo : le n m) (read : Reads J n f (extra a))
    (atom : EdgeRead p raw f a)
    (logic : Logic d (Test.top _) f (Env.edit p d).under)
    (fresh : Unchanged (Test.top _) ((Env.edit p d).under (extra a)) (f a))
    (low : lt (precondition a) d)
    (body : ∀ u : Point L (Env.slots p d), B₀.holds u.arg u.col → (f a).pos u)
    (source : Env.At d b w.arg (input a) c)
    (left : Evaluated p raw B₀ w.col c w.arg x y)
    (right : Evaluated p raw B₀ w.col c w.arg x z)
    (diff : (oppositeAt (J.mem n)).holds (y,z) w.col)
    (step : Point.Step (num 22) w v)
    (total : (f (precondition a)).pos w) : False := by
  have oc := Env.Good.ok w.valid source
  have ox := R.member oc left.1
  obtain ⟨e,g,off,atX⟩ := Env.install p w.valid (varLow low) ox
  let u : Point L (Env.slots p d) := ⟨w.col,w.time,e,w.bound,w.src,w.front,g⟩
  have h : Alt (num 0) w u := ⟨rfl,rfl,off⟩
  have t := (off _ (indices a).second _).mp source
  have hit := atom u x c atX t left.1
  have two := compareAnswers (hi := J.forbid lo) (E := J.mem n) (A := (f a).pos)
    body left right h atX diff
  obtain ⟨o,e,k⟩ := ((Env.edit p d).changes L (num 0)).lift step trivial h
  obtain ⟨r,q,j⟩ := Frame.parts (i := 21) (j := 1) e
  have no := rejectOnly lo read (extraNe a) logic fresh (argR (subLow low)) q two
  have bad := (logic.imp (subLow low)).block j ((f _).pos.stable q hit) no
  exact logic.allClash low k ((f _).pos.stable step total) bad

#print axioms againstPremise
end LTF.TOP3.Command.Heredity.Unique
