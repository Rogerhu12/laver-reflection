import LTF.TOP3.OrbitSeries
import LTF.TOP3.OrbitPoints
import LTF.TOP3.CommandSign
import LTF.A.DefTerm

/-! Definability of the time bound in a proof induction. Only codes
of the initial time, row and tuple are quantified. At a nonstandard
bound the last time is recovered by PA addition. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table Act Digit)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X j i n u v : M} {T : Table s t}
variable {P : Slots T h M} {L : Series T h H l}

def addr (i j x : M) := pair i (pair j x)

def live (s t h H l X : M) (ok : M → M → Prop) (n i j x : M) :=
  le (add i n) l ∧ lt j (pow (num 2) s) ∧ (∀ u, lt u h → Act s t j u u) ∧
  (∃ v y z, Digit (pow s (S H)) X (add i n) v ∧ Digit s v H y ∧ Act s t j y z) ∧
  ∃ v y z, Digit (pow s (S H)) X i v ∧ Digit s v (num 0) y ∧
    Act s t j y z ∧ ok z x

def Inside (L : Series T h H l) (P : Slots T h M) (n i j x : M) :=
  le (add i n) l ∧ Row T h j ∧ lt (T.action j (L.col (add i n) H)) s ∧
    P.ok (T.action j (L.col i (num 0))) x

theorem Inside.graph {x : M} (c : Chain T h H l X) :
    live s t h H l X P.ok n i j x ↔ Inside c.series P n i j x := by
  constructor
  · rintro ⟨len,small,fix,⟨v,y,z,d,a,b⟩,w,p,q,e,f,g,ok⟩
    obtain ⟨_,k,eq⟩ := (T.graph small _ _).mp b
    obtain ⟨_,_,eq'⟩ := (T.graph small _ _).mp g
    refine ⟨len,⟨small,fun i hi => ((T.graph small _ _).mp (fix i hi)).2.2⟩,?_,?_⟩
    · change lt (T.action j (track s H X (add i n) H)) s
      unfold track block
      rw [read_eq d,read_eq a,eq]
      exact k
    · change P.ok (T.action j (track s H X i (num 0))) x
      unfold track block
      rw [read_eq e,read_eq f,eq']
      exact ok
  · rintro ⟨len,row,m,ok⟩
    obtain ⟨d,a,b⟩ := c.atIndex len
    obtain ⟨e,f,g⟩ := c.atIndex (le_trans (le_add_right ..) len)
    have z := c.series.earlier (le_add_right ..) len m
    have head := (g.map z).bound (zero_le _)
    refine ⟨len,row.small,?_,⟨_,_,_,d,a _ (le_refl _),(T.graph row.small _ _).mpr
      ⟨b.top,m,rfl⟩⟩,_,_,_,e,f _ (zero_le _),(T.graph row.small _ _).mpr
      ⟨g.bound (zero_le _),head,rfl⟩,ok⟩
    intro k kh
    have ks := lt_of_lt_of_le kh g.base
    exact (T.graph row.small _ _).mpr ⟨ks,ks,row.fix _ kh⟩

theorem Inside.realize {x : M} (b : Inside L P n i j x) :
    ∃ w v : Point L P, Point.Step n w v ∧ w.time = i ∧
      w.col = image T j (L.col i) ∧ w.arg = x := by
  obtain ⟨len,row,m,ok⟩ := b
  have low := le_trans (le_add_right ..) len
  have start := (L.front _ low).map (L.earlier (le_add_right ..) len m)
  have finish := (L.front _ len).map m
  have dst := P.extend ok (L.atMost (le_add_right ..) len m) (finish.bound (zero_le _))
  let w : Point L P := ⟨_,i,x,low,⟨_,row,rfl⟩,start,ok⟩
  let v : Point L P := ⟨_,add i n,x,len,⟨_,row,rfl⟩,finish,dst⟩
  exact ⟨w,v,⟨rfl,rfl,j,row,rfl,rfl⟩,rfl,rfl,rfl⟩

def Listed (L : Series T h H l) (P : Slots T h M)
    (a : M → Sign (Point.frame L P)) (test : M → M → Prop) :=
  ∀ c (w : Point L P) j, Row T h j → w.col = image T j (L.col w.time) →
    ((a c).neg w ↔ test c (addr w.time j w.arg))

theorem Listed.iff_valid {a : M → Sign (Point.frame L P)} {test : M → M → Prop}
    (law : Listed L P a test) (n c : M) :
    Valid (Test.top (Point.frame L P)) a n c ↔
      ∀ i j x, Inside L P n i j x → ¬ test c (addr i j x) := by
  constructor
  · intro f i j x g h
    obtain ⟨w,v,e,time,col,arg⟩ := g.realize
    have eq := law c w j g.2.1 (by rw [time]; exact col)
    rw [time,arg] at eq
    exact f e ⟨trivial,eq.mpr h⟩
  · intro f w v e p
    change Point.Step n w v at e
    obtain ⟨time,_,j,row,src,dst⟩ := e
    refine f w.time j w.arg ?_ ((law c w j row src).mp p.2)
    refine ⟨by rw [← time]; exact v.bound,row,?_,?_⟩
    · rw [← time]
      change lt (image T j (L.col v.time) H) s
      rw [← dst]
      exact v.front.top
    · change P.ok (image T j (L.col w.time) (num 0)) w.arg
      rw [← src]
      exact w.valid

theorem dpDigitAt {k : Nat} {a b f g : (Fin k → M) → M}
    (ua : DT a) (ub : DT b) (uf : DT f) (ug : DT g) :
    DP (fun e => Digit (a e) (b e) (f e) (g e)) :=
  app₄ (R := Digit) (by unfold Definable₄ Digit S; definable) ua ub uf ug

omit [IsPA M] in
private theorem listedFalse {n : Nat} : DP (n := n) (M := M) (fun _ => False) := by
  refine ⟨[],fun _ _ => ⟨.neg (.eq (.num 0) (.num 0)),fun _ => ?_⟩⟩
  exact ⟨fun h => h rfl,False.elim⟩

theorem expressed {c : Chain T h H l X} {a : M → Sign (Point.frame c.series P)}
    {test : M → M → Prop} (law : Listed c.series P a test)
    (d : Definable₂ test) (ok : Definable₂ P.ok) :
    Definable₂ (Valid (Test.top (Point.frame c.series P)) a) := by
  have e : Valid (Test.top (Point.frame c.series P)) a =
      (fun n z => ∀ i j x, live s t h H l X P.ok n i j x → ¬ test z (addr i j x)) := by
    funext n z
    apply propext
    rw [law.iff_valid]
    simp only [Inside.graph (P := P) c]
  rw [e]
  unfold Definable₂ live addr le
  repeat' first
    | apply E.Coded.PAQuery.dpAct
    | apply dpDigitAt
    | apply app₂ d
    | apply app₂ ok
    | apply dp_all
    | apply listedFalse
    | apply dp_imp
    | apply dp_ex
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dt_add

#print axioms expressed
end LTF.TOP3.Command
