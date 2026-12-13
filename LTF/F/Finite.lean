import LTF.F.Packet

/-! Uniform finite witness sentence. The length variable codes
length minus one. There is no LT premise here. -/
namespace LTF.F.Internal.Finite
open Laver.Arith

variable {n : Nat} {Γ : Context n}

theorem notAllFail (p q : Form (n+2))
    (h : Proof Γ (.neg (.all (.ex (.and p (.neg q)))))) :
    Proof Γ (.ex (.all (.imp p q))) := by
  let win := Form.all (.imp p q)
  let bad := Form.and p (.neg q)
  let every := Form.all (.neg win)
  apply Proof.negI (q := .all (.ex bad))
  · apply Proof.gen
    apply Proof.negI (q := win)
    · apply Proof.gen
      apply Proof.intro
      apply Proof.reductio (q := bad)
      · exact .pair ((Proof.here p _).more _) (.here _ _)
      · exact ((Proof.here (.all (.neg bad)) (raiseCtx (every :: Γ))).fresh.more p).more _
    · exact (Proof.here every Γ).fresh.more _
  · exact h.more _

variable (D : Triple) (X : Triple.Diagram)

def bad : Context 3 := [D.fails,D.accepted]
def localCtx : Context 6 :=
  [X.values,(D.finalAt X).lift,D.accepted.lift.lift.lift]

def data : Form 6 := .and D.bound (skip (skip D.payload))
def statement : Form 0 :=
  .all (.all (.all (.imp D.accepted (.ex (.all (.imp D.trial D.hit))))))

/-- Exclude a single final realization using just the current trial,
its name list and acceptance. No other failing trial is used. -/
theorem clash
    (values : Proof (bad D) (.all (.all (.imp (D.finalAt X) (.ex X.values)))))
    (read : Proof (localCtx D X) (data D)) :
    Proof (raiseCtx (raiseCtx (bad D))) (.neg (D.finalAt X)) := by
  let Δ := raiseCtx (raiseCtx (bad D))
  let fin := D.finalAt X
  have old := Proof.here fin Δ
  have choose := (values.fresh.fresh.more fin).mp old
  have perList : Proof (fin :: Δ) (.all (.imp X.values (data D))) := by
    apply Proof.gen
    apply Proof.intro
    apply read.weak
    intro p hp
    simp only [localCtx, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.tail _ (.head _)))
  exact .negI ((Payload.mapEx perList).mp choose) old.snd.fst.snd

/-- Collect the lengths before opening the chosen realization.
All three outer codes stay universally quantified. -/
theorem uniform
    (length : Proof (bad D) (.ex X.enough))
    (gather : Proof (bad D) (.all (.ex (D.batch X).cover)))
    (values : Proof (bad D) (.all (.all (.imp (D.finalAt X) (.ex X.values)))))
    (read : Proof (localCtx D X) (data D)) : PA (statement D) := by
  have noFinal := clash D X values read
  have none : Proof (bad D) (.all (.neg X.enough)) := by
    apply Proof.gen
    apply Proof.negI (q := .all (.neg (D.batch X).cover))
    · apply Proof.gen
      apply Proof.negI (q := D.finalAt X)
      · exact .pair ((Proof.here X.enough.lift _).more _) (.here _ _)
      · exact (noFinal.more X.enough.lift).more _
    · exact gather.fresh.more _
  have e : Proof [D.accepted] (.neg D.fails) := .negI none length
  exact .gen (.gen (.gen (.intro (notAllFail D.trial D.hit e))))


/-- Only this last application uses the existence of trials. -/
theorem reflection (w : PA (statement D)) (s : PA D.supply) :
    PA (.imp ltSentence D.rfn) := by
  apply D.lower s
  let win := Form.all (.imp D.trial D.hit)
  let pair := Form.and D.trial (.neg D.hit)
  have select : Proof D.counter (.ex win) :=
    (w.fresh.fresh.fresh.closed : Proof D.counter
        (.imp D.accepted (.ex win))).mp (.hyp (.tail _ (.head _)))
  have no : Proof D.counter (.all (.neg win)) := by
    have miss := (Proof.here D.fails D.context).fresh
    apply Proof.gen
    apply Proof.negI (q := .all (.neg pair))
    · apply Proof.gen
      apply Proof.negI (q := D.hit)
      · exact ((Proof.here win (raiseCtx D.counter)).fresh.more pair).mp
          (Proof.here pair _).fst
      · exact (Proof.here pair _).snd
    · exact miss.more _
  exact .negI no select

#check statement
#check reflection
#print axioms reflection
#check uniform
#print axioms notAllFail
#print axioms clash
#print axioms uniform
end LTF.F.Internal.Finite
