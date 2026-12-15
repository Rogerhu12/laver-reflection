import LTF.TOPJOIN.Payment

/-! The PA induction on prices quantifies only over a time, a
source row and an assignment. The same row is used in both tests
and in both endpoint conditions. -/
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
open LTF.TOP2
variable {chain : Chain T h H l X}
  (J : Core chain.series p d k v hd) (A : Extra chain.series p d k v hd)

theorem windowPoints (r : Inside L (Env.slots p d) n i j x) :
    ∃ w z : Site L p d, Pinned.Step n w z ∧ code w = addr i j x := by
  obtain ⟨len,row,m,ok⟩ := r
  have low := le_trans (le_add_right ..) len
  have start := (L.front _ low).map (L.earlier (le_add_right ..) len m)
  have finish := (L.front _ len).map m
  have dst := (Env.slots p d).extend ok
    (L.atMost (le_add_right ..) len m) (finish.bound (zero_le _))
  let w : Site L p d := ⟨⟨_,i,x,low,⟨_,row,rfl⟩,start,ok⟩,j,row,rfl⟩
  let z : Site L p d := ⟨⟨_,add i n,x,len,⟨_,row,rfl⟩,finish,dst⟩,j,row,rfl⟩
  exact ⟨w,z,⟨rfl,rfl,rfl⟩,rfl⟩

theorem pointsInside (e : Pinned.Step n w o) :
    Inside L (Env.slots p d) n w.point.time w.src w.point.arg := by
  refine ⟨e.lim,w.row,e.live,?_⟩
  have valid := w.point.valid
  rw [w.col] at valid
  exact valid

theorem definablePaid (g : Good chain.series (Env.edit p d) atom v d)
    (room : le (fresh k) d) :
    Definable₂ (Price.Paid priced (initial J A).holds (voted J A) (refused J A) k) := by
  obtain ⟨F,f,m⟩ := J.initDef
  obtain ⟨G,t,r⟩ := A.initDef
  obtain ⟨Y,y,b₁⟩ := J.postDef
  obtain ⟨Z,z,b₂⟩ := A.postDef
  let R := ordinary (C := chain) g hd room
  let book : Price.Book priced (initial J A).holds (voted J A) (refused J A) k :=
    { code := fun w q => code w = q
      window := fun n a => R.window (mul (num 11) n) a ∧ F a ∧ G a
      pos := fun i a => (Y i a ∧ Z i a) ∧ PosRow v d b i a
      neg := fun i a => (Y i a ∧ Z i a) ∧ AskRow v d b i a
      windowDef := dp_and
        (app₂ R.windowDef (dt_mul (dt_const _) (dt_var 0)) (dt_var 1))
        (dp_and (app₁ f (dt_var 1)) (app₁ t (dt_var 1)))
      posDef := dp_and (dp_and y z) (posDef v d b)
      negDef := dp_and (dp_and y z) (askDef v d b)
      realize := by
        rintro n a ⟨⟨i,j,x,l,rfl⟩,u,v⟩
        obtain ⟨w,o,e,eq⟩ := windowPoints
          ((Inside.graph (P := Env.slots p d) chain).mp l)
        rw [← eq] at u v
        exact ⟨w,o,e,⟨(m w).mp u,(r w).mp v⟩,eq⟩
      locate := by
        intro n w o step good
        refine ⟨code w,⟨?_,(m w).mpr good.1,(r w).mpr good.2⟩,rfl⟩
        exact ⟨_,_,_,(Inside.graph chain).mpr (pointsInside step),rfl⟩
      posAt := by
        rintro w a rfl i l
        exact and_congr (and_congr (b₁ i l w) (b₂ i l w))
          (posAt g hd room w.row w.col l)
      negAt := by
        rintro w a rfl i l
        exact and_congr (and_congr (b₁ i l w) (b₂ i l w))
          (askAtRow g hd room w.row w.col l) }
  exact book.definablePaid

theorem finishPaid (g : Good chain.series (Env.edit p d) atom v d)
    (extra : lt (S d) H) (room : le (fresh k) d)
    (start : ∃ w z, priced (add k n) w z ∧ lt (num 3) w.point.time ∧ J.init w) :
    ∃ w z, priced n w z ∧ paid J A k w := by
  obtain ⟨w,z,p,time,h⟩ := start
  obtain ⟨w',z',a,b,c⟩ := A.beginAt (B := J.init) (fun _ => J.startKeep) p time h
  obtain ⟨u,o,step,s⟩ := Price.paidAt (n := n) (ticket J A g extra room)
    (definablePaid J A g room) ⟨w',z',a,b,c⟩
  exact ⟨u,o,step,(paid_iff J A k u).mpr s⟩

#print axioms finishPaid
end LTF.TOPJOIN
