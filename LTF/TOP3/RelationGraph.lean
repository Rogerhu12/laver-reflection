import LTF.TOP3.RelationCost
import LTF.TOP3.EnvRelation
import LTF.TOP3.ColumnPaths

/-! The induction predicate quantifies the two assignments at one
row of the same trial. Both signs are read from the same table. -/
namespace LTF.TOP3.Command.Env.Comparison
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l b d n v a X : M}
    {T : Table s t} {L : Series T h H l} {P : Slots T h M}
    {p : Finite P b} {Sg : M → Sign (Point.frame L (slots p d))}

def Traceable (L : Series T h H l) (p : Finite P b) (d v : M)
    (Sg : M → Sign (Point.frame L (slots p d))) :=
  ∀ z, lt z d → ∀ (w : Point L (slots p d)) j, Row T h j →
    w.col = image T j (L.col w.time) →
      ((Sg z).pos w ↔ Pos v z (addr w.time j w.arg)) ∧
      ((Sg z).neg w ↔ Neg v z (addr w.time j w.arg))

theorem traceable {atom : M → M → Prop}
    (g : Command.Good L (edit p d) atom v d) (hd : lt d H) :
    Traceable L p d v (tests L (slots p d) v hd) :=
  fun _ low w _ r c => ⟨g.pos hd low w r c,g.negative hd low w r c⟩

def atRow (e : Comparison L P) (d b i j x y : M) :=
  e.same d b (image T j (L.col i)) x y

def Fit (B : M → M → M → M → Prop) (d b i j x y : M) :=
  ∀ z q t, At d b x z q → At d b y z t → B i j q t

theorem fitDef {B : M → M → M → M → Prop} (r : Definable₄ B) (d b : M) :
    Definable₄ (Fit B d b) := by
  unfold Definable₄ Fit
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply dpAt <;> first | apply dt_var | apply dt_const
  apply dp_imp
  · apply dpAt <;> first | apply dt_var | apply dt_const
  exact app₄ r (dt_var 3) (dt_var 4) (dt_var 1) (dt_var 0)

theorem fitRow (e : Comparison L P) (p : Finite P b) (d : M) :
    ∃ B : M → M → M → M → Prop, Definable₄ B ∧
      ∀ {n i j x y}, Inside L (slots p d) n i j x → Inside L (slots p d) n i j y →
        (B i j x y ↔ e.atRow d b i j x y) := by
  obtain ⟨r,k,h⟩ := e.read
  refine ⟨Fit r d b,fitDef k d b,?_⟩
  intro n i j x y f g
  have ok : Good P d b (T.action j (L.col i (num 0))) x := f.2.2.2
  have valid : Good P d b (T.action j (L.col i (num 0))) y := g.2.2.2
  have front := L.earlier (i := i) (le_add_right i n) f.1 f.2.2.1
  have low := le_trans (le_add_right i n) f.1
  have eq (a u z : M) (t : At d b x a u) (w : At d b y a z) :
      r i j u z ↔ e.holds (image T j (L.col i)) u z :=
    h ⟨low,f.2.1,front,ok.ok t⟩ ⟨low,f.2.1,front,valid.ok w⟩
  exact ⟨fun m a u z t w => (eq a u z t w).mp (m a u z t w),
    fun m a u z t w => (eq a u z t w).mpr (m a u z t w)⟩

theorem graph (e : Comparison L P) (q : Traceable L p d v Sg) (low : lt a d) :
    (e.paired p d).Bound n (Sg a) ↔
      ∀ i j x y, Inside L (slots p d) n i j x → Inside L (slots p d) n i j y →
        e.atRow d b i j x y → Pos v a (addr i j x) → ¬ Neg v a (addr i j y) := by
  constructor
  · intro cl i j x y f g r yes no
    obtain ⟨w,z,path,time,col,arg⟩ := f.realize
    obtain ⟨u,_,_,ti,co,ar⟩ := g.realize
    have pw := (q a low w j f.2.1 (by rw [time,col])).1
    have nu := (q a low u j g.2.1 (by rw [ti,co])).2
    rw [time,arg] at pw
    rw [ti,ar] at nu
    have rel : e.sync w u := by
      refine ⟨time.trans ti.symm,col.trans co.symm,?_⟩
      rw [col,arg,ar]
      exact r
    exact cl path ⟨⟨u,rel,nu.mpr no⟩,pw.mpr yes⟩
  rintro cl w z path ⟨⟨u,r,no⟩,yes⟩
  change Point.Step n w z at path
  change e.sync w u at r
  obtain ⟨j,f,src,_⟩ := path.inside
  have g : Inside L (slots p d) n w.time j u.arg :=
    ⟨f.1,f.2.1,f.2.2.1,by
      change (slots p d).ok (image T j (L.col w.time) (num 0)) u.arg
      rw [← src,r.2.1]
      exact u.valid⟩
  have hit := (q a low u j f.2.1 (by rw [← r.1,← r.2.1,src])).2.mp no
  rw [← r.1] at hit
  exact cl _ _ _ _ f g (by unfold atRow; rw [← src]; exact r.2.2)
    ((q a low w j f.2.1 src).1.mp yes) hit

variable {c : Chain T h H l X}

theorem graphDef (e : Comparison c.series P)
    {Sg : M → Sign (Point.frame c.series (slots p d))}
    (q : Traceable c.series p d v Sg) :
    Definable (fun z => lt z d → WF z → (e.paired p d).Bound z (Sg z)) := by
  obtain ⟨B,df,anchor⟩ := e.fitRow p d
  have eq : (fun z => lt z d → WF z → (e.paired p d).Bound z (Sg z)) =
      fun z => lt z d → WF z → ∀ i j x y,
        Inside c.series (slots p d) z i j x → Inside c.series (slots p d) z i j y →
        B i j x y → Pos v z (addr i j x) → ¬ Neg v z (addr i j y) := by
    funext z
    apply propext
    constructor
    · intro h l w i j x y f g r
      exact (e.graph q l).mp (h l w) i j x y f g ((anchor f g).mp r)
    · intro h l w
      apply (e.graph q l).mpr
      exact fun i j x y f g r => h l w i j x y f g ((anchor f g).mpr r)
  rw [eq]
  have ins := insideDef (P := slots p d) c (liftFinite p d).dom
  unfold Definable Pos Neg addr
  repeat' first
    | apply LTF.TOP3.Run.dpWf
    | apply app₄ ins
    | apply app₄ df
    | apply dp_mark
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem onTrial (e : Comparison c.series P)
    {Sg : M → Sign (Point.frame c.series (slots p d))}
    (q : Traceable c.series p d v Sg)
    (f : Logic d (Test.top (Point.frame c.series (slots p d))) Sg (edit p d).under)
    (eq : ∀ i j, lt (equal i j) d → (e.paired p d).Bound (num 7) (Sg (equal i j)))
    (mem : ∀ i j, lt (LTF.H.pack 1 [i,j]) d →
      (e.paired p d).Bound (num 7) (Sg (LTF.H.pack 1 [i,j])))
    (a : M) : lt a d → WF a → (e.paired p d).Bound a (Sg a) :=
  Parallel.inductionBound f (e.graphDef q) (fun _ k => e.updates p k) eq mem a

#print axioms graphDef
#print axioms onTrial
end LTF.TOP3.Command.Env.Comparison
