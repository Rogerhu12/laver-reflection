import LTF.DESCENT.TrialQueue
import LTF.TOP3.WireCost

/-! Fresh assignments and simultaneous decisions for *internal* syntax.
An installed counterexample is a genuine one-step rejection test.
All the alternatives retain the same residual interval. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l d b e a f i j u v x y r n k q c m : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Env.Finite P b}
variable {w z : Scene L p d}
open LTF.LA2.Checker (quant)
open LTF.TOP2
variable {A : M → Sign (frame L p d)}
variable {atom : M → M → Prop}

theorem lowCode (low : lt (pair q e) k) (room : le (fresh k) d) : lt q d :=
  lt_trans (fst_lt_pair _ _) (lt_trans (freshAbove _) (lt_of_lt_of_le (freshIncreases low) room))

theorem fitHere (low : lt (pair q e) k) (room : le (fresh k) d) : Fits e d :=
  (fits (snd_lt_pair _ _)).raise (lt_of_lt_of_le (freshIncreases low) room)

theorem offers (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (extra : lt (S d) H) (room : le (fresh k) d) :
    Price.Branches (frame L p d).Step (fun _ => True)
      (yes (tests L (Env.slots p d) v hd)) (ask (tests L (Env.slots p d) v hd)) k := by
  let A := tests L (Env.slots p d) v hd
  intro a ha n pos neg w u path ok
  rcases LTF.H.zero_or_pair a with rfl | ⟨q,e,rfl⟩
  · obtain ⟨_,r,_⟩ := Point.splitEnd path
    refine pos r ⟨ok,?_⟩
    intro i f eq
    have h := pair_pos i f
    rw [← eq] at h
    exact (lt_irrefl _ h).elim
  have low := lowCode ha room
  by_cases bd : Binder q
  · obtain ⟨i,c,rfl⟩ := bd
    have atX := lt_of_lt_of_le (freshIncreases ha) room
    obtain ⟨K,U⟩ := g.universal (x := i) (a := c) hd low
    refine (rejectAt e U.rejects).branch (rejectAt e (A (quant i c)).reject)
      (P := prior A (pair (quant i c) e)) (n := n) ?_ ?_ path ok
    · intro x y step t
      obtain ⟨z,edit,_,bad⟩ := (U.read (w := atEnv e x) trivial).mp t.2
      obtain ⟨f,chg⟩ := LTF.H6.Assignment.replaceName i (fresh (pair (quant i c) e)) e
      obtain ⟨z',change,r⟩ := install (varLow low) atX (fits (snd_lt_pair _ _)) chg edit
      obtain ⟨_,run,_⟩ := ((Env.edit p d).changes L (fresh (pair (quant i c) e))).lift
        step trivial change
      refine neg run ⟨keptOff atX change t.1,askBinder.mpr ⟨f,chg,?_⟩⟩
      rw [r]
      exact bad
    intro x y step t
    exact pos step ⟨t.1,yesAt.mpr t.2⟩
  have second : ∃ B, Reject (A q).neg B := by
    have tall : lt (S (depth q)) H := lt_of_le_of_lt
      (LTF.TOP3.Wire.succMono (le_trans (depthLow q) (succ_le_of_lt low))) extra
    unfold A
    rw [testNeg _ _ _ hd low]
    exact ⟨_,(hull L (Env.slots p d) (le_of_lt (affordable hd low))
      (Pos v q)).deny.reject L tall⟩
  obtain ⟨B,opp⟩ := second
  exact (rejectAt e (A q).reject).branch (rejectAt e opp)
    (P := prior A (pair q e)) (n := n)
    (by intro x y step t; exact pos step ⟨t.1,yesAt.mpr t.2⟩)
    (by intro x y step t; exact neg step ⟨t.1,(askAt bd).mpr t.2⟩) path ok

theorem askClash (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (room : le (fresh k) d) :
    Price.Exclusive (yes (tests L (Env.slots p d) v hd))
      (ask (tests L (Env.slots p d) v hd)) k := by
  rintro a ha w pos (⟨q,e,rfl,_,t⟩ | ⟨i,q,e,f,rfl,r,bad⟩)
  · exact noClash _ _ ha w pos ⟨q,e,rfl,t⟩
  obtain ⟨K,U⟩ := g.universal (x := i) (a := q) hd (lowCode ha room)
  have step := changed w (fitHere ha room) (lt_of_lt_of_le (freshIncreases ha) room) r
  exact U.rejects.clash ((U.read trivial).mpr ⟨_,step,trivial,bad⟩) (yesAt.mp pos)

noncomputable def counter (A : M → Sign (frame L p d)) (a : M) : Test (frame L p d) where
  holds := ask A a
  stable path := moveAsk (fun q e => (A q).neg.stable (atStep e path))
  cov move := moveAsk (fun q e => (A q).neg.cov (atMove e move))

theorem recover (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (room : le (fresh k) d) (a : M) (ha : lt a k)
    (path : Point.Step (num 1) w z) (t : ask (tests L (Env.slots p d) v hd) a w) :
    no (tests L (Env.slots p d) v hd) a z := by
  let A := tests L (Env.slots p d) v hd
  have pairAt : ∃ q e, a = pair q e := by
    rcases t with ⟨q,e,h,_⟩ | ⟨i,q,e,_,h,_⟩
    · exact ⟨_,_,h⟩
    exact ⟨_,_,h⟩
  obtain ⟨q,e,rfl⟩ := pairAt
  exact noAt.mpr ((rejectAt e (A q).reject).now (P := counter A (pair q e))
    (fun {_} h pos => askClash g hd room _ ha _ (yesAt.mpr pos) h) path t)

#print axioms offers
#print axioms askClash
#print axioms recover
end LTF.DESCENT.Trial
