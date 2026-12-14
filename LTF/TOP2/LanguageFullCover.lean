import LTF.TOP3.FullPrograms
import LTF.G.Rows

/-!
# A transitive set containing a prescribed representative

Collect all the labels admitted at the first coordinate of each
image of the original column. Use the last coordinate as support.
A member of a represented label may enter only at a later height.
On the returning row its raw representative is fixed because its
parent was already admitted at the first coordinate. Its admission
at the returned first coordinate is enough for the closure clause.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Shelter

open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X x y n r l z U E a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def initial (P : Slots T h M) (U E j z : M) :=
  Row T h j ∧ lt (T.action j E) s ∧ P.ok (T.action j U) z

theorem family (p : Env.Finite P b) (low : le U E) :
    Relative.Family P E (initial P U E) where
  defin := by
    have e : initial P U E = fun j z => Row T h j ∧
        ∃ u v, ActionAt T j U u ∧ ActionAt T j E v ∧ lt v s ∧ P.ok u z := by
      funext j z
      apply propext
      exact ⟨fun ⟨w,m,a⟩ => ⟨w,_,_,⟨w.small,rfl⟩,⟨w.small,rfl⟩,m,a⟩,
        fun ⟨w,_,_,⟨_,rfl⟩,⟨_,rfl⟩,m,a⟩ => ⟨w,m,a⟩⟩
    rw [e]
    unfold Definable₂
    repeat' first
      | apply dpRow
      | apply dpActionAt
      | apply app₂ p.dom
      | apply dp_ex
      | apply dp_and
      | apply dp_lt
      | apply dt_const
      | apply dt_var
  small := by
    rintro j z ⟨w,m,t⟩
    exact ⟨w,m,P.extend t (T.act_mono low) m⟩
  congr := by
    rintro j k z _ v e ⟨_,m,a⟩
    exact ⟨v,by rw [← e _ (le_refl _)]; exact m,by rw [← e _ low]; exact a⟩
  move := by
    rintro j q k z w t m ⟨v,_,o⟩
    have lim := lt_of_le_of_lt (T.act_mono low) m
    refine ⟨t.row w v,m,?_⟩
    rw [t.action] at lim ⊢
    exact P.valid o w lim

abbrev Prepared (w : Assign c g p d) (a : M) :=
  Represents g p (w.col H) (initial (slots g p) (w.col (num 0)) (w.col H)) a

theorem prepare (w : Assign c g p d) (height : le (num 2) H)
    (small : lt (S (w.col H)) s) : ∃ a, Prepared w a := by
  have low := w.front.mono (zero_le _) (le_refl _)
  exact collectLow g (family (finite g p) low) (twoSteps w.front height)
    (le_trans w.front.start low) small (fun _ _ t => t.2.2)

/-- Two successive universal edits may change either argument.
Only the column, support and value of the chosen set are retained. -/
structure Pin (w : Assign c g p d) (a k : M) (u : Assign c g p d) (j : M) : Prop where
  row : Row T h j
  edge : Edge T h H (image T j w.col) u.col
  fits : le (T.action j (S (w.col H))) (u.col (num 0))
  value : Env.At d b u.arg k (P.push j a)

theorem Pin.later (g : Pin w a k u j) (e : Point.Step n u o) : Pin w a k o j := by
  have act : Edge T h H (image T j w.col) o.col := by
    rcases zero_le n with l|l
    · exact g.edge.trans (Point.forward e l)
    rw [← l] at e
    rw [← Point.same e]
    exact g.edge
  refine ⟨g.row,act,?_,?_⟩
  · rcases zero_le n with l|l
    · exact le_trans g.fits (le_of_lt ((Point.forward e l).before (zero_le _) (zero_le _)))
    rw [← l] at e
    rw [← Point.same e]
    exact g.fits
  rw [e.2.1]
  exact g.value

theorem Pin.shift (t : Pin w a k u j) (ok : (slots g p).ok (S (w.col H)) a)
    (e : Point.Move u o) : ∃ r, Pin w a k o r := by
  obtain ⟨q,row,col,arg⟩ := e
  obtain ⟨r,m⟩ := compose T q j
  have lim : lt (T.action q (u.col H)) s := by
    change lt (image T q u.col H) s
    rw [← col]
    exact o.front.top
  have fit : le (T.action r (S (w.col H))) (o.col (num 0)) := by
    rw [m.action,col]
    exact T.act_mono t.fits
  refine ⟨r,m.row row t.row,?_,fit,?_⟩
  · rw [m.image_eq,col]
    exact t.edge.map lim
  have top := lt_of_le_of_lt fit (o.front.bound (zero_le _))
  rw [← P.mul (oldOk g ok) row t.row m top,arg]
  exact Env.moved (finite g p) u.valid row ((u.front.map lim).bound (zero_le _)) t.value

theorem Pin.edit (t : Pin w a k u j) (ne : k ≠ n)
    (e : (Env.edit (finite g p) d).under n u o) : Pin w a k o j := by
  refine ⟨t.row,?_,?_,(e.2.2 k ne _).mp t.value⟩
  · rw [← e.2.1]
    exact t.edge
  rw [← e.2.1]
  exact t.fits

def watch (w : Assign c g p d) (rep : Prepared w a) (k : M) :
    Test (Point.frame c.series (Env.slots (finite g p) d)) where
  holds z := ∃ j, Pin w a k z j
  stable := by
    rintro _ _ _ e ⟨j,t⟩
    exact ⟨j,t.later e⟩
  cov := by
    rintro _ _ e ⟨j,t⟩
    exact t.shift rep.1 e

private theorem shut (high : lt d H) (mark : le (num 2) d)
    (rep : Prepared w a) (tr : Pin w a k u j)
    (m : presentIn p raw (u.col (num 0)) x (P.push j a))
    (child : presentIn p raw (u.col (num 0)) y x)
    (no : (contains g p).deny.holds (y,P.push j a) u.col) : False := by
  have lim := u.front.bound (zero_le _)
  obtain ⟨z,⟨_,_,early⟩,eq⟩ := (rep.fullRead tr.row tr.fits lim).mp m
  have base : le h s := u.front.base
  have self := fullSelf g p (u := u.col (num 0)) (x := y) (by
    obtain ⟨_,_,m⟩ := child
    exact m.unpack.2.1)
  obtain ⟨b',mb,same⟩ := presentCongr g base self eq child
  have now := (slots g p).extend early
    (le_of_lt (tr.edge.before (zero_le _) (zero_le _))) lim
  have admitted := (restrictedRows g p).member now mb
  obtain ⟨q,r,t⟩ := Relative.returning tr.row tr.edge high
  have fixed := restrictedPrior g p early now mb t.witness.row
  have original : initial (slots g p) (w.col (num 0)) (w.col H) r b' := by
    refine ⟨t.comp.row t.row tr.row,t.small (le_of_lt high),?_⟩
    change (slots g p).ok (image T r w.col (num 0)) b'
    rw [t.agree _ (zero_le _)]
    exact admitted
  have sm := lt_of_le_of_lt (T.act_mono (u.front.mono mark (le_of_lt high))) t.low
  have low := lt_of_le_of_lt (T.act_mono (u.front.mono (zero_le _) (le_of_lt high))) t.low
  have size : le (T.action r (S (w.col H))) (T.action q (u.col (num 0))) := by
    rw [t.comp.action]
    exact T.act_mono tr.fits
  have moved := Full.act g same t.row low
  change P.push q b' = b' at fixed
  rw [fixed] at moved
  rw [numeral 1,numeral 0] at sm
  apply no q t.row sm
  change presentIn p raw (T.action q (u.col (num 0))) (P.push q y) (P.push q (P.push j a))
  rw [P.mul (oldOk g rep.1) t.row tr.row t.comp (lt_of_le_of_lt size low)]
  exact (rep.fullRead (t.comp.row t.row tr.row) size low).mpr ⟨b',original,moved⟩

def stepBody (k j n : M) := arrow (conj (holds j k) (holds n j)) (holds n k)

def closure (k j n : M) := quant j (quant n (stepBody k j n))

def code (i k j n : M) := quant i (existsC k (conj (holds i k) (closure k j n)))

section Commands
variable (tbl : Certified c g p v d) (logic : Legal c g p v hi) (mark : le (num 2) d)
include tbl logic mark

private theorem closedAt (lo : lt (closure k j n) d) (kj : k ≠ j) (kn : k ≠ n)
    (rep : Prepared w a) (orig : watch w rep k u) (step : Point.Step (num 5) u o) :
    (verdict c g p v hi (closure k j n)).pos o := by
  apply logic.allYes (k := 4) (D := watch w rep k) lo step orig
  rintro w' z' u' time ⟨r,t⟩ change
  apply logic.allYes (k := 3) (D := watch w rep k) (subLow lo) time ⟨r,t.edit kj change⟩
  rintro a' b' c' path ⟨r,m⟩ edit
  have l := subLow (subLow lo)
  apply logic.elimPair (D := watch w rep k) l _ ⟨r,m.edit kn edit⟩ path
  rintro z ⟨q,tr⟩ parent child no
  obtain ⟨b,atB⟩ := Env.Good.get z.valid (varLow lo)
  obtain ⟨b',atB'⟩ := Env.Good.get z.valid (varLow (subLow lo))
  have e := conjLow (argL l)
  exact shut hi mark rep tr ((fullMem (w := z) tbl hi e.1 atB tr.value).1.mp parent)
    ((fullMem (w := z) tbl hi e.2 atB' atB).1.mp child)
    ((fullMem (w := z) tbl hi (argR l) atB' tr.value).2.mp no)

private theorem opened (lo : lt (code i k j n) d) (ik : i ≠ k) (kj : k ≠ j) (kn : k ≠ n) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 11) (code i k j n) := by
  apply logic.validAll (k := 10) lo
  apply validAt
  intro w z path
  obtain ⟨m,first,last⟩ := Frame.parts (i := 1) (j := 9) path
  have edge := Point.forward first zero_lt_one
  have small := lt_of_le_of_lt (succ_le_of_lt edge.sep) (m.front.bound (zero_le _))
  obtain ⟨x,atX⟩ := Env.Good.get w.valid (varLow lo)
  obtain ⟨a,rep⟩ := prepare w (le_trans mark (le_of_lt hi)) small
  have h := subLow lo
  obtain ⟨z',hit,r,tr⟩ := enter w rep.1 first k (exLow h).1
  apply logic.exLater (k := 7) h last hit
  intro u step
  obtain ⟨o,later,finish⟩ := Frame.parts (i := 5) (j := 2) step
  have l := (exLow h).2
  apply logic.andYes l finish
  · apply (verdict c g p v hi (holds i k)).pos.stable later
    have here := tr.kept _ ik ik x atX
    apply (fullMem (w := z') tbl hi (conjLow l).1 here tr.value).1.mpr
    apply (rep.fullRead tr.row tr.fits (z'.front.bound (zero_le _))).mpr
    have legal := (slots g p).valid (Env.Good.ok w.valid atX) tr.row
      (tr.edge.src.bound (zero_le _))
    exact ⟨_,⟨tr.row,tr.edge.src.top,legal⟩,fullSelf g p (oldOk g (Env.Good.ok z'.valid here))⟩
  exact closedAt tbl logic mark (conjLow l).2 kj kn rep
    ⟨r,tr.row,tr.edge,tr.fits,tr.value⟩ later

end Commands

def formulaAt (i k j n : Nat) : B.Fm :=
  .all i (B.ZFHelpers.exF k (B.ZFHelpers.andF (.mem i k)
    (.all j (.all n (.imp (B.ZFHelpers.andF (.mem j k) (.mem n j)) (.mem n k))))))

def formula : B.Fm := formulaAt 0 1 2 3

theorem closed (i : Nat) : formula.free i = false := by
  simp [formula,formulaAt,B.ZFHelpers.exF,B.ZFHelpers.andF,B.Fm.free]
  <;> grind

private theorem rawCode (i k j n : Nat) :
    (num (formulaAt i k j n).code : M) = code (num i) (num k) (num j) (num n) := by
  simp only [formulaAt,B.ZFHelpers.exF,B.ZFHelpers.andF,
    B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem fullCover (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (mark : le (num 2) d) (lo : lt (num formula.code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 11) (num formula.code) := by
  rw [formula,rawCode] at lo ⊢
  have ne {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b := fun e => h (num_inj.mp e)
  intro w z path no
  exact opened tbl logic mark lo (ne (by decide)) (ne (by decide)) (ne (by decide)) path no

theorem cover {α : Type} {r : α → α → Prop} (h : B.Valid r formula) (x : α) :
    ∃ a, r x a ∧ G.Closed r a := by
  have m := h (fun _ => x) x
  simp only [formula,formulaAt,B.holds_exF,B.holds_andF,B.Fm.Holds] at m
  obtain ⟨a,b,t⟩ := m
  exact ⟨a,b,fun y hy z hz => t y z ⟨hy,hz⟩⟩

#print axioms fullCover
#print axioms cover
end LTF.TOP3.Command.Heredity.Expiry.Shelter
