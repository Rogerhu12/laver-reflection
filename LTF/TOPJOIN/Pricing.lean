import LTF.TOPJOIN.Projection

/-! A signed decision with a fresh counterexample protects any
earlier test which is insensitive to that one fresh slot. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z e c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}
open LTF.LA2.Checker (quant)

theorem installOver (low : lt i d) (slot : lt x d) (fit : Fits e x)
    (assign : H6.Assignment.Change e i x f)
    (edit : Pinned.alter (Env.edit p d) i (over e w) o) :
    ∃ y, Pinned.alter (Env.edit p d) x w y ∧ over f y = o := by
  obtain ⟨z,a,t⟩ := install (w := w.point) (z := o.point) low slot fit assign edit.2
  have col : z.col = image T w.src (L.col z.time) := by rw [← a.2.1,← a.1,w.col]
  exact ⟨⟨z,w.src,w.row,col⟩,⟨rfl,a⟩,
    sameSite (src := over f ⟨z,w.src,w.row,col⟩) (dst := o) t edit.1⟩

theorem decideAt (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (extra : lt (S d) H) (room : le (fresh k) d) (ha : lt a k)
    (free : Keeps B (fresh a)) (path : Pinned.Step (S n) w o) (ok : B w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧
      (yes (tests L (Env.slots p d) v hd) a y.point ∨
        ask (tests L (Env.slots p d) v hd) a y.point) := by
  let A := tests L (Env.slots p d) v hd
  rcases LTF.H.zero_or_pair a with rfl | ⟨q,e,rfl⟩
  · obtain ⟨z,t,_⟩ := Pinned.Step.split (n := n) (m := num 1) path
    refine ⟨w,z,t,ok,.inl ?_⟩
    intro i f eq
    have h := pair_pos i f
    rw [← eq] at h
    exact (lt_irrefl _ h).elim
  have low := lowCode ha room
  apply Classical.byContradiction
  intro absent
  by_cases bd : LTF.DESCENT.Trial.Binder q
  · obtain ⟨i,c,rfl⟩ := bd
    have atX := lt_of_lt_of_le (freshIncreases ha) room
    obtain ⟨K,U⟩ := Pinned.universal (i := i) (a := c) g hd low
    refine (rejectOver e U.rejects).branch
      (rejectOver e (Pinned.signs L (Env.slots p d) v hd (quant i c)).reject)
      (P := B) (n := n) ?_ ?_ path ok
    · intro y z step t
      obtain ⟨a,edit,_,bad⟩ := (U.read (w := over e y) trivial).mp t.2
      obtain ⟨f,chg⟩ := H6.Assignment.replaceName i (fresh (pair (quant i c) e)) e
      obtain ⟨y',change,r⟩ := installOver (varLow low) atX (fits (snd_lt_pair _ _)) chg edit
      obtain ⟨u,run,_⟩ := (Pinned.changes (L := L) (Env.edit p d)
        (fresh (pair (quant i c) e))).lift step trivial change
      refine absent ⟨y',u,run,free change t.1,.inr (askBinder.mpr ⟨f,chg,?_⟩)⟩
      have same : atEnv f y'.point = a.point := congrArg Pinned.point r
      rw [same]
      exact bad
    intro y z step t
    exact absent ⟨y,z,step,t.1,.inl (yesAt.mpr t.2)⟩
  have second : ∃ D, Reject (Pinned.signs L (Env.slots p d) v hd q).neg D := by
    have tall : lt (S (depth q)) H := lt_of_le_of_lt
      (LTF.TOP3.Wire.succMono (le_trans (depthLow q) (succ_le_of_lt low))) extra
    change ∃ D, Reject (Pinned.pull (tests L (Env.slots p d) v hd q).neg) D
    rw [testNeg _ _ _ hd low]
    exact ⟨_,Pinned.reject (hull L (Env.slots p d) (le_of_lt (affordable hd low))
      (Pos v q)).deny L tall⟩
  obtain ⟨D,opp⟩ := second
  exact (rejectOver e (Pinned.signs L (Env.slots p d) v hd q).reject).branch
    (rejectOver e opp) (P := B) (n := n)
    (by intro y z step t; exact absent ⟨y,z,step,t.1,.inl (yesAt.mpr t.2)⟩)
    (by intro y z step t; exact absent ⟨y,z,step,t.1,.inr ((askAt bd).mpr t.2)⟩) path ok

#print axioms decideAt
end LTF.TOPJOIN
