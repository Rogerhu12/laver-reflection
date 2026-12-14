import LTF.B.FromTape.WalkAtomView
import LTF.B.FromTape.WalkBind
import LTF.B.FromTape.WalkValue

/-! The two witnesses of an atomic test are compared at common
temporaries. The first choice preserves stability at the second slot.
The two comparisons only require names above the current context. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal member andS exS)
open Translate (high atom atomAt)
open Fresh (Shift)
open Change (Result diff)
open MatrixEnv (Bi)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {d f g p q C s u x y i t a b z : M}
variable {R : M → M → M} {T : M → Prop}

def AtTerm (d z f p : M) := TermScope d z z f p ∧
  ∀ C s u, Run d f p C s u → ∀ t r w, lt C t → Shift z t s r → Shift (high z) t u w →
    Bi C r w

theorem Value.atTerm (h : Value d z z f p) : AtTerm d z f p :=
  ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,
    fun C s u r t i j _ => (h.2.2.2.2 C s u r).2.2 t i j⟩

variable [IsPA M]

private theorem moveFirst (rel : R = equal ∨ R = member) (ne : y ≠ x)
    (silent : Stable x g) (h : Shift x t (exS y (andS f (andS g (R x y)))) s) :
    ∃ a, s = exS y (andS a (andS g (R t y))) ∧ Shift x t f a := by
  obtain ⟨_,rfl,opened⟩ := Change.pullEx (i := y)
    (a := andS f (andS g (R x y))) ne h
  obtain ⟨a,r,rfl,ha,hr⟩ := Change.pullConj (a := f) (c := andS g (R x y)) opened
  have move : Result x t (R x y) (R t y) :=
    changeRelation rel (.inl ⟨rfl,rfl⟩) (.inr ⟨ne,rfl⟩)
  have e := ((silent t).conj move) r hr
  subst r
  exact ⟨a,rfl,ha⟩

private theorem moveSecond (rel : R = equal ∨ R = member) (ne : x ≠ y)
    (silent : Stable y f) (h : Shift y t (andS f (andS g (R x y))) s) :
    ∃ b, s = andS f (andS b (R x t)) ∧ Shift y t g b := by
  obtain ⟨a,_,rfl,ha,rest⟩ := Change.pullConj (a := f) (c := andS g (R x y)) h
  obtain ⟨b,r,rfl,hb,hr⟩ := Change.pullConj (a := g) (c := R x y) rest
  have move : Result y t (R x y) (R x t) :=
    changeRelation rel (.inr ⟨ne,rfl⟩) (.inl ⟨rfl,rfl⟩)
  have ea := silent t a ha
  have er := move r hr
  subst a r
  exact ⟨b,rfl,hb⟩

private theorem identical (wc : Formed C) (wa : Formed a) : Bi C a a := by
  have h : Under C a a :=
    ⟨wc,Syntax.imp wa wa,(Local.discharge wc (Local.ident wa)).closed⟩
  exact ⟨h,h⟩

theorem atomWith (rel : R = equal ∨ R = member)
    (h : AtTerm d d f p) (k : AtTerm d (S d) g q) :
    Paired.FormulaLink (E T) d (atom d f g R) (atomAt d p q R) := by
  refine ⟨(Scope.atom rel h.1 k.1).2.1,?_⟩
  intro C s u e
  obtain ⟨a,b,m,n,rfl,rfl,left,right,sa,sm,sb,sn⟩ := (env.mp e).atomView rel h.1 k.1
  obtain ⟨wa,wm⟩ := left.forms h.1.1 h.1.2.1
  obtain ⟨wb,wn⟩ := right.forms k.1.1 k.1.2.1
  have ws := Syntax.ex (S d) (Syntax.conj wa
    (Syntax.conj wb (formedAtomRelation rel d (S d))))
  have wt := Syntax.ex (high (S d)) (Syntax.conj wm
    (Syntax.conj wn (formedAtomRelation rel (high d) (high (S d)))))
  refine Bounded.bind (x := d) (y := high d) false (high (S d)) ws wt ?_
  intro t r w fc _ bound hs hu
  have above := lt_of_le_of_lt (le_add_right (S d) (num 3)) bound
  have nd := (diff (lt_succ_self d)).symm
  obtain ⟨a',rfl,ha⟩ := moveFirst rel nd sb hs
  obtain ⟨m',rfl,hm⟩ := moveFirst rel (highNe nd) sn hu
  have first := h.2 C a m left t a' m' fc ha hm
  have pa := sa.after (diff above) ha
  have pm := sm.after (diff bound) hm
  have innerS := Syntax.conj ha.view.2.2.1 (Syntax.conj wb (formedAtomRelation rel t (S d)))
  have innerT := Syntax.conj hm.view.2.2.1 (Syntax.conj wn (formedAtomRelation rel t (high (S d))))
  refine Bounded.bind (x := S d) (y := high (S d)) false t innerS innerT ?_
  intro v r w fc _ _ hs hu
  obtain ⟨b',rfl,hb⟩ := moveSecond rel (diff above).symm pa hs
  obtain ⟨n',rfl,hn⟩ := moveSecond rel (diff bound).symm pm hu
  have second := k.2 C b n right v b' n' fc hb hn
  exact Bounded.combine first (Bounded.combine second
    (identical left.context (formedAtomRelation rel t v)))

theorem atomRule (rel : R = equal ∨ R = member)
    (h : Value d d d f p) (k : Value d (S d) (S d) g q) :
    Paired.FormulaLink (E Values) d (atom d f g R) (atomAt d p q R) :=
  atomWith rel h.atTerm k.atTerm

#check atomRule
#print axioms atomRule
end LTF.B.FromTape.Witness.Walk
