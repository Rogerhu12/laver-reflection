import LTF.TOP2.LanguageFullCopies

/-!
# One common bound for doubletons on a graded trial

Choose the bound before either member is known. Both input labels
must be members of the original parent in the same column. The
witness for their doubleton is installed only after reading them.
The double negation charges one step for the returning-row argument,
concurrently with the six steps for the doubleton formula.

Two applications of the resulting sentence give the box for ordered
pairs. No uniqueness of labels with equal member sets is required.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Boxes
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds pairBody)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X x y n r l z a e f m : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

/-- Retain both the old parent slot and the slot of the chosen bound. -/
private def watch (w : Assign c g p d) (rep : Copies.Wide w a)
    (src : Env.At d b w.arg e m) (f : M) :
    Test (Point.frame c.series (Env.slots (finite g p) d)) where
  holds z := ∃ j, Shelter.Pin w a f z j ∧ Env.At d b z.arg e (P.push j m)
  stable := by
    rintro n u o path ⟨j,tr,read⟩
    exact ⟨j,tr.later path,by rw [path.2.1]; exact read⟩
  cov := by
    rintro u o ⟨q,row,col,arg⟩ ⟨j,tr,read⟩
    obtain ⟨r,move⟩ := compose T q j
    have lim : lt (T.action q (u.col H)) s := by
      change lt (image T q u.col H) s
      rw [← col]
      exact o.front.top
    have small := (u.front.map lim).bound (zero_le _)
    have fit : le (T.action r (S (w.col H))) (o.col (num 0)) := by
      rw [move.action,col]
      exact T.act_mono tr.fits
    have top := lt_of_le_of_lt fit (o.front.bound (zero_le _))
    refine ⟨r,⟨move.row row tr.row,?_,fit,?_⟩,?_⟩
    · rw [move.image_eq,col]
      exact tr.edge.map lim
    · rw [← P.mul (oldOk g rep.1) row tr.row move top,arg]
      exact Env.moved (finite g p) u.valid row small tr.value
    have low := lt_of_le_of_lt (T.act_mono (le_trans (w.front.mono (zero_le _) (le_refl _))
      (le_of_lt (lt_succ_self _)))) top
    rw [← P.mul (oldOk g (Env.Good.ok w.valid src)) row tr.row move low,arg]
    exact Env.moved (finite g p) u.valid row small read

private theorem transfer (rep : Copies.Wide w a) (src : Env.At d b w.arg e m)
    (en : e ≠ n) (fn' : f ≠ n) (change : (Env.edit (finite g p) d).under n u o)
    (t : watch w rep src f u) : watch w rep src f o := by
  obtain ⟨j,tr,read⟩ := t
  exact ⟨j,tr.edit fn' change,(change.2.2 e en _).mp read⟩

private structure Apart (e f i j k r : M) : Prop where
  ef : e ≠ f
  ei : e ≠ i
  ej : e ≠ j
  ek : e ≠ k
  fi : f ≠ i
  fj : f ≠ j
  fk : f ≠ k
  ik : i ≠ k
  jk : j ≠ k
  ir : i ≠ r
  jr : j ≠ r
  kr : k ≠ r

def found (f i j k r : M) :=
  existsC k (conj (opposite (opposite (holds k f))) (quant r (pairBody i j k r)))

def both (e f i j k r : M) :=
  quant i (quant j (arrow (holds i e) (arrow (holds j e) (found f i j k r))))

def code (e f i j k r : M) := quant e (existsC f (both e f i j k r))

section
variable (tbl : Certified c g p v d)
include tbl

private theorem memberAfter (lo : lt (holds i e) d) (ik : i ≠ k) (ek : e ≠ k)
    (change : (Env.edit (finite g p) d).under k u o)
    (yes : (verdict c g p v hi (holds i e)).pos u) :
    (verdict c g p v hi (holds i e)).pos o := by
  obtain ⟨x,a⟩ := Env.Good.get u.valid (Names.lhs (j := 1) e lo)
  have small : lt e d := lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) lo
  obtain ⟨y,b⟩ := Env.Good.get u.valid small
  apply (fullMem (w := o) tbl hi lo ((change.2.2 i ik _).mp a) ((change.2.2 e ek _).mp b)).1.mpr
  rw [← change.2.1]
  exact (fullMem (w := u) tbl hi lo a b).1.mp yes

variable (logic : Legal c g p v hi) (mark : le (num 5) d)
include logic mark

private theorem within {u' : Assign c g p d}
    (le₁ : lt (holds i e) d) (le₂ : lt (holds j e) d)
    (low : lt (opposite (opposite (holds k f))) d) (ik : i ≠ k) (jk : j ≠ k)
    (rep : Copies.Wide w a) (src : Env.At d b w.arg e m)
    (atX : Env.At d b u.arg i x) (atY : Env.At d b u.arg j y)
    (pair : CoupleAt u x y z) (tracked : trackName u pair.1 k k u')
    (known : watch w rep src f u')
    (hx : (verdict c g p v hi (holds i e)).pos u')
    (hy : (verdict c g p v hi (holds j e)).pos u')
    (step : Point.Step (num 6) u' o) :
    (verdict c g p v hi (opposite (opposite (holds k f)))).pos o := by
  obtain ⟨mid,start,tail⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 1) (j := 5) step
  rw [logic.flip low]
  apply (verdict c g p v hi (opposite (holds k f))).neg.stable tail
  apply (verdict c g p v hi (opposite (holds k f))).reject.now
    (P := ((watch w rep src f).both (trackName u pair.1 k k)).both
      ((verdict c g p v hi (holds i e)).pos.both (verdict c g p v hi (holds j e)).pos))
    _ start ⟨⟨known,tracked⟩,hx,hy⟩
  rw [logic.flip (insideNeg low)]
  rintro t ⟨⟨⟨q,pin,read⟩,⟨l,follow⟩⟩,yesX,yesY⟩ no
  have old := (slots g p).valid (Env.Good.ok w.valid src) pin.row
    (pin.edge.src.bound (zero_le _))
  have mx := (fullMem (w := t) tbl hi le₁ (follow.kept i ik ik _ atX) read).1.mp yesX
  have my := (fullMem (w := t) tbl hi le₂ (follow.kept j jk jk _ atY) read).1.mp yesY
  have h3 := le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 5))) mark
  exact Copies.against hi h3 rep pin old mx my
    (Copies.ofTrace follow pair (Env.Good.ok u.valid atX) (Env.Good.ok u.valid atY))
    ((fullMem (w := t) tbl hi (insideNeg (insideNeg low)) follow.value pin.value).2.mp no)

private theorem packPair (ne : Apart e f i j k r)
    (le₁ : lt (holds i e) d) (le₂ : lt (holds j e) d) (lo : lt (found f i j k r) d)
    (rep : Copies.Wide w a) (src : Env.At d b w.arg e m)
    (known : watch w rep src f u)
    (hx : (verdict c g p v hi (holds i e)).pos u)
    (hy : (verdict c g p v hi (holds j e)).pos u)
    (step : Point.Step (num 11) u o) :
    (verdict c g p v hi (found f i j k r)).pos o := by
  obtain ⟨x,atX⟩ := Env.Good.get u.valid (Names.lhs (j := 1) e le₁)
  obtain ⟨y,atY⟩ := Env.Good.get u.valid (Names.lhs (j := 1) e le₂)
  obtain ⟨mid,first,rest⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 1) (j := 10) step
  have edge := Point.forward first zero_lt_one
  have small := lt_of_le_of_lt (succ_le_of_lt edge.sep) (mid.front.bound (zero_le _))
  have h₂ := le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 5)))
    (le_trans mark (le_of_lt hi))
  obtain ⟨z,pair⟩ := makeCouple u h₂ small (Env.Good.ok u.valid atX) (Env.Good.ok u.valid atY)
  obtain ⟨next,edit,tr⟩ := enter u pair.1 first k (exLow lo).1
  apply logic.exLater (k := 8) lo rest edit
  intro y' path
  obtain ⟨t,time,last⟩ := Frame.parts (i := 6) (j := 2) path
  have low := (exLow lo).2
  apply logic.andYes low last
  · exact within tbl logic mark le₁ le₂ (conjLow low).1 ne.ik ne.jk rep src atX atY pair tr
      (transfer rep src ne.ek ne.fk edit ((watch w rep src f).stable first known))
      (memberAfter tbl le₁ ne.ik ne.ek edit ((verdict c g p v hi (holds i e)).pos.stable first hx))
      (memberAfter tbl le₂ ne.jk ne.ek edit ((verdict c g p v hi (holds j e)).pos.stable first hy))
      time
  apply logic.allYes (k := 5) (D := trackName u pair.1 k k) (conjLow low).2 time tr
  rintro _ _ _ stage ⟨q,t⟩ change
  exact coupleTest tbl logic (subLow (conjLow low).2) ne.ik ne.jk ne.ir ne.jr
    atX atY pair ⟨q,t.atArg ne.kr change rfl⟩ stage

private theorem afterBoth (ne : Apart e f i j k r)
    (lo : lt (both e f i j k r) d)
    (rep : Copies.Wide w a) (src : Env.At d b w.arg e m)
    (known : watch w rep src f u) (step : Point.Step (num 15) u o) :
    (verdict c g p v hi (both e f i j k r)).pos o := by
  apply logic.allYes (k := 14) (D := watch w rep src f) lo step known
  intro w₁ u₁ o₁ time t change
  apply logic.allYes (k := 13) (D := watch w rep src f) (subLow lo) time
    (transfer rep src ne.ei ne.fi change t)
  intro w₂ u₂ o₂ path q edit
  have h := subLow (subLow lo)
  rw [numeral 12] at path
  apply (logic.imp h).abstracted (P := watch w rep src f) _ path
    (transfer rep src ne.ej ne.fj edit q)
  intro w₃ u₃ path₃ p₃
  refine (verdict c g p v hi (arrow (holds j e) (found f i j k r))).reject.clash ?_
    ((verdict c g p v hi (arrow (holds j e) (found f i j k r))).neg.stable path₃ p₃.2.2)
  rw [numeral 11] at path₃
  apply (logic.imp (argR h)).abstracted
    (P := (watch w rep src f).both (verdict c g p v hi (holds i e)).pos)
    _ path₃ ⟨p₃.1,p₃.2.1⟩
  intro w₄ u₄ path₄ p₄
  exact (verdict c g p v hi (found f i j k r)).reject.clash
    (packPair tbl logic mark ne (argL h) (argL (argR h)) (argR (argR h))
      rep src p₄.1.1 p₄.1.2 p₄.2.1 path₄)
    ((verdict c g p v hi (found f i j k r)).neg.stable path₄ p₄.2.2)

private theorem opened (ne : Apart e f i j k r) (lo : lt (code e f i j k r) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 19) (code e f i j k r) := by
  apply logic.validAll (k := 18) lo
  apply validAt
  intro w o step
  obtain ⟨t,first,next⟩ := Frame.parts (i := 1) (j := 17) step
  have edge := Point.forward first zero_lt_one
  have small := lt_of_le_of_lt (succ_le_of_lt edge.sep) (t.front.bound (zero_le _))
  obtain ⟨x,src⟩ := Env.Good.get w.valid (varLow lo)
  obtain ⟨a,rep⟩ := Copies.five mark hi w small
  have h := subLow lo
  obtain ⟨u,edit,q,tr⟩ := enter w rep.1 first f (exLow h).1
  apply logic.exLater (k := 15) h next edit
  intro y path
  exact afterBoth tbl logic mark ne (exLow h).2 rep src
    ⟨q,⟨tr.row,tr.edge,tr.fits,tr.value⟩,tr.kept _ ne.ef ne.ef x src⟩ path

end

open B.ZFHelpers (exF andF iffF orF)

def formulaAt (e f i j k r : Nat) : B.Fm :=
  .all e (exF f (.all i (.all j
    (.imp (.mem i e) (.imp (.mem j e) (exF k
      (andF (.neg (.neg (.mem k f))) (.all r (iffF (.mem r k)
        (orF (.eq r i) (.eq r j)))))))))))

def formula : B.Fm := formulaAt 0 1 2 3 4 5

theorem closed (i : Nat) : formula.free i = false := by
  simp [formula,formulaAt,exF,andF,iffF,orF,B.Fm.free]
  <;> grind

private theorem rawCode (e f i j k r : Nat) :
    (num (formulaAt e f i j k r).code : M) = code (num e) (num f) (num i) (num j) (num k) (num r) := by
  simp only [formulaAt,exF,andF,iffF,orF,
    B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem fullBox (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (mark : le (num 5) d) (lo : lt (num formula.code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 19) (num formula.code) := by
  rw [formula,rawCode] at lo ⊢
  have ne {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b := fun e => h (num_inj.mp e)
  intro w z path no
  exact opened tbl logic mark
    ⟨ne (by decide),ne (by decide),ne (by decide),ne (by decide),
     ne (by decide),ne (by decide),ne (by decide),ne (by decide),
     ne (by decide),ne (by decide),ne (by decide),ne (by decide)⟩ lo path no

theorem doubles {α : Type} {r : α → α → Prop} (h : B.Valid r formula) (t : α) :
    ∃ a, ∀ x y, r x t → r y t → ∃ p, r p a ∧ G.Double r x y p := by
  have m := h (fun _ => t) t
  simp only [formula,formulaAt,B.holds_exF,B.holds_andF,B.holds_iffF,
    B.holds_orF,B.Fm.Holds] at m
  obtain ⟨a,all⟩ := m
  refine ⟨a,?_⟩
  intro x y hx hy
  obtain ⟨p,mem,law⟩ := all x y hx hy
  exact ⟨p,Classical.byContradiction mem,law⟩

theorem box {α : Type} {r : α → α → Prop} (h : B.Valid r formula) (t : α) :
    ∃ b, ∀ x y, r x t → r y t → ∃ p, r p b ∧ G.OP r x y p := by
  obtain ⟨a,d⟩ := doubles h t
  obtain ⟨b,e⟩ := doubles h a
  refine ⟨b,?_⟩
  intro x y hx hy
  obtain ⟨u,hu,left⟩ := d x x hx hx
  obtain ⟨v,hv,right⟩ := d x y hx hy
  obtain ⟨p,hp,both⟩ := e u v hu hv
  exact ⟨p,hp,u,v,left,right,both⟩

#print axioms fullBox
#print axioms doubles
#print axioms box
end LTF.TOP3.Command.Heredity.Expiry.Boxes
