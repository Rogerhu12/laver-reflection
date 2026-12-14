import LTF.TOP3.FullDouble
import LTF.TOP2.LanguageFullCover

/-!
# Matching two doubletons born at different coordinates

A doubleton produced late may have a different label and support
from a doubleton produced on a shorter column. Compare their raw
members at every future image, then apply the introduction rule
for Full. This does not use extensionality of the final quotient.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Copies
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Return)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X x y n r l z U E a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {w u o : Assign c g p d}

structure Double (g : Graded P raw rank s) (p : Env.Finite P b) (i x y z : M) : Prop where
  low : lt i s
  okX : P.ok i x
  okY : P.ok i y
  okZ : P.ok i z
  reads : ∀ j v, Row T h j → le (T.action j i) v → lt v s → ∀ b,
    presentIn p raw v b (P.push j z) ↔
      Full p raw v b (P.push j x) ∨ Full p raw v b (P.push j y)

theorem ofRep (earlyX : (slots g p).ok E x) (earlyY : (slots g p).ok E y)
    (rep : Represents g p E (couple (slots g p) E x y) z) :
    Double g p (S E) x y z := by
  have ok := oldOk g rep.1
  have low := (g.context.initial ok).1
  refine ⟨low,P.extend (oldOk g earlyX) (le_of_lt (lt_succ_self _)) low,
    P.extend (oldOk g earlyY) (le_of_lt (lt_succ_self _)) low,ok,?_⟩
  intro j v row fit lim b
  have l := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self E)))
    (lt_of_le_of_lt fit lim)
  rw [rep.fullRead row fit lim]
  constructor
  · rintro ⟨t,⟨_,_,e⟩,h⟩
    rcases e with rfl|rfl
    · exact .inl h
    exact .inr h
  rintro (h|h)
  · exact ⟨_,⟨row,l,.inl rfl⟩,h⟩
  exact ⟨_,⟨row,l,.inr rfl⟩,h⟩

theorem Double.raise (o : Double g p i x y z) (l : le i v) (lim : lt v s) :
    Double g p v x y z :=
  ⟨lim,P.extend o.okX l lim,P.extend o.okY l lim,P.extend o.okZ l lim,
    fun j u row fit => o.reads j u row (le_trans (T.act_mono l) fit)⟩

theorem Double.move (o : Double g p i x y z) (row : Row T h j)
    (lim : lt (T.action j i) s) :
    Double g p (T.action j i) (P.push j x) (P.push j y) (P.push j z) := by
  refine ⟨lim,P.valid o.okX row lim,P.valid o.okY row lim,P.valid o.okZ row lim,?_⟩
  intro q v r fit high
  obtain ⟨k,m⟩ := compose T q j
  have f : le (T.action k i) v := by rw [m.action]; exact fit
  have low := lt_of_le_of_lt f high
  rw [P.mul o.okZ r row m low,P.mul o.okX r row m low,P.mul o.okY r row m low]
  exact o.reads k v (m.row r row) f high

theorem ofTrace (t : Following w z k n u j)
    (rep : CoupleAt w x y z)
    (ox : (slots g p).ok (w.col (num 0)) x) (oy : (slots g p).ok (w.col (num 0)) y) :
    Double g p (u.col (num 0)) (P.push j x) (P.push j y) (P.push j z) := by
  have l := w.front.mono (zero_le _) (le_refl _)
  have o := ofRep ((slots g p).extend ox l w.front.top)
    ((slots g p).extend oy l w.front.top) rep
  have sm := u.front.bound (zero_le _)
  exact (o.move t.row (lt_of_le_of_lt t.fits sm)).raise t.fits sm

variable {x' y' z' : M}

theorem Double.same (u : Double g p i x y z) (v : Double g p i x' y' z')
    (hx : Full p raw i x x') (hy : Full p raw i y y') : Full p raw i z z' := by
  refine introduceFull g ⟨u.low,u.okZ,v.okZ,?_⟩
  intro j k row fit sm
  have low := lt_of_le_of_lt fit sm
  have a := Full.raise g (Full.act g hx row low) fit sm
  have b := Full.raise g (Full.act g hy row low) fit sm
  have ok := P.extend (P.valid u.okZ row low) fit sm
  have ok' := P.extend (P.valid v.okZ row low) fit sm
  constructor
  · intro r m
    have d := (u.reads j k row fit sm r).mp (presentRaw g ok m)
    exact (v.reads j k row fit sm r).mpr (d.imp
      (fun t => Full.chain g t a) (fun t => Full.chain g t b))
  intro r m
  have d := (v.reads j k row fit sm r).mp (presentRaw g ok' m)
  obtain ⟨z₀,hit,e⟩ := (u.reads j k row fit sm r).mpr (d.imp
    (fun t => Full.chain g t (Full.rev g a)) (fun t => Full.chain g t (Full.rev g b)))
  exact ⟨z₀,hit,Full.rev g e⟩

/-- The first two gaps pay for a pair that is already admitted
by the third coordinate. -/
theorem early (u : Assign c g p d) (height : le (num 3) H)
    (ox : (slots g p).ok (u.col (num 0)) x) (oy : (slots g p).ok (u.col (num 0)) y) :
    ∃ z, (slots g p).ok (u.col (num 3)) z ∧ Double g p (u.col (num 3)) x y z := by
  have m : lt (num 2 : M) (num 3) := num_lt.mpr (by decide)
  have le₂ := le_trans (le_of_lt m) height
  have low := u.front.mono (zero_le _) le₂
  have hi := succ_le_of_lt (u.front.inc m height)
  have lim := u.front.bound height
  have endAt := lt_of_le_of_lt hi lim
  have a := (slots g p).extend ox low (u.front.bound le₂)
  have b₁ := (slots g p).extend oy low (u.front.bound le₂)
  have f := pairFamily (finite g p) (restrictedLocal g p) a b₁
  have valid : ∀ j z, couple (slots g p) (u.col (num 2)) x y j z →
      (slots g p).ok (T.action j (u.col (num 0))) z := by
    rintro j z ⟨row,l,t⟩
    have bound := lt_of_le_of_lt (T.act_mono low) l
    rcases t with rfl|rfl
    · exact (slots g p).valid ox row bound
    exact (slots g p).valid oy row bound
  obtain ⟨z,rep⟩ := collectLow g f (twoSteps (u.front.cut le₂) (le_refl _))
    (le_trans u.front.start low) endAt valid
  exact ⟨z,(slots g p).extend rep.1 hi lim,(ofRep a b₁ rep).raise hi lim⟩

abbrev Wide (w : Assign c g p d) (a : M) :=
  Represents g p (w.col H) (Shelter.initial (slots g p) (w.col (num 3)) (w.col H)) a

theorem five (h5 : le (num 5) d) (hi : lt d H) (w : Assign c g p d)
    (small : lt (S (w.col H)) s) : ∃ a, Wide w a := by
  have h := le_trans h5 (le_of_lt hi)
  have h4 := le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 5))) h
  have h3 := le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 4))) h4
  have edge := w.front.inc (num_lt.mpr (by decide : 3 < 4)) h4
  have last := w.front.inc (lt_of_lt_of_le (num_lt.mpr (by decide : 4 < 5)) h) (le_refl _)
  have low := w.front.mono h3 (le_refl _)
  exact collectLow g (Shelter.family (finite g p) low)
    (succ_le_of_lt (lt_of_le_of_lt (succ_le_of_lt edge) last))
    (le_trans w.front.start (w.front.mono (zero_le _) (le_refl _))) small (fun _ _ t => t.2.2)

/-- The two arguments need only be members of a parent that was
present in the original image. Each therefore has a representative
fixed by the returning row, including when that representative
became admissible after the original height. -/
theorem against (high : lt d H) (h3 : le (num 3) d)
    (rep : Wide w a) (tr : Shelter.Pin w a k u j)
    (old : (slots g p).ok (T.action j (w.col (num 0))) i)
    (mx : presentIn p raw (u.col (num 0)) x i) (my : presentIn p raw (u.col (num 0)) y i)
    (pair : Double g p (u.col (num 0)) x y z)
    (no : (contains g p).deny.holds (z,P.push j a) u.col) : False := by
  obtain ⟨q,r,t⟩ := Relative.returning tr.row tr.edge high
  have lim := u.front.bound (zero_le _)
  have now := (slots g p).extend old
    (le_of_lt (tr.edge.before (zero_le _) (zero_le _))) lim
  have earlier {b' : M} (m : presentIn p raw (u.col (num 0)) b' i) :
      ∃ b₀, (slots g p).ok (u.col (num 0)) b₀ ∧ Full p raw (u.col (num 0)) b' b₀ ∧
        P.push q b₀ = b₀ := by
    obtain ⟨b₀,e,f⟩ := m
    exact ⟨b₀,(restrictedRows g p).member now e,f,restrictedPrior g p old now e t.witness.row⟩
  obtain ⟨x₀,ox,ex,fx⟩ := earlier mx
  obtain ⟨y₀,oy,ey,fy⟩ := earlier my
  have h := le_trans h3 (le_of_lt high)
  obtain ⟨z₀,oz,copy⟩ := early u h ox oy
  have small := lt_of_le_of_lt (T.act_mono (u.front.mono (zero_le _) (le_of_lt high))) t.low
  have rise : le (u.col (num 3)) (T.action q (u.col (num 0))) := by
    rw [← t.agree _ h3]
    change le (T.action r (w.col (num 3))) _
    rw [t.comp.action]
    exact T.act_mono (le_of_lt (tr.edge.before h (zero_le _)))
  have lx := Full.act g ex t.row small
  have ly := Full.act g ey t.row small
  rw [fx] at lx
  rw [fy] at ly
  have matched := (pair.move t.row small).same (copy.raise rise small) lx ly
  have original : Shelter.initial (slots g p) (w.col (num 3)) (w.col H) r z₀ := by
    refine ⟨t.comp.row t.row tr.row,t.small (le_of_lt high),?_⟩
    change (slots g p).ok (image T r w.col (num 3)) z₀
    rw [t.agree _ h3]
    exact oz
  have two := le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 3))) h3
  have sm := lt_of_le_of_lt (T.act_mono (u.front.mono two (le_of_lt high))) t.low
  have size : le (T.action r (S (w.col H))) (T.action q (u.col (num 0))) := by
    rw [t.comp.action]
    exact T.act_mono tr.fits
  rw [numeral 1,numeral 0] at sm
  apply no q t.row sm
  change presentIn p raw (T.action q (u.col (num 0))) (P.push q z) (P.push q (P.push j a))
  rw [P.mul (oldOk g rep.1) t.row tr.row t.comp (lt_of_le_of_lt size small)]
  exact (rep.fullRead (t.comp.row t.row tr.row) size small).mpr ⟨z₀,original,matched⟩

#print axioms Double.same
#print axioms early
#print axioms against
end LTF.TOP3.Command.Heredity.Expiry.Copies
