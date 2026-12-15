import LTF.HUGE.Shift
import LTF.HUGE.Decode
import LTF.EXPORT.LogicalFormation

/-! Primitive syntax certificates for the two new proof predicates.
These operations compile directly to the first three row tags. No
theorem from the embedding scheme is used as a syntax certificate. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.A.Model.Sequence (Prov)
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes (close)
open LTF.EXPORT.Logical (left_lt right_lt child_lt)
variable {M : Type} [Ops M] {I : SchemeData M}
  {p q a b x y z t : M}

/-- Formation above any bound on the code, with self-substitution. -/
def Typed (I : SchemeData M) (p : M) :=
  (∀ h, lt p h → Prov (row I) (H.pack 0 [p,h])) ∧
    ∀ x, Prov (row I) (H.pack 2 [p,x,x,p])

def Clear (I : SchemeData M) (p x : M) :=
  Prov (row I) (H.pack 1 [p,x])

def Unary (I : SchemeData M) (x p : M) :=
  Typed I p ∧ ∀ z, z ≠ x → Clear I p z

variable [IsPA M]

theorem typedAt (h : Typed I p) : Formed I p :=
  ⟨_,h.1 (S p) (lt_succ_self p)⟩

theorem makeWF {h : M} (g : WF (refs (Prov (row I))) p h) :
    Prov (row I) (H.pack 0 [p,h]) :=
  close (finite I) (.inl (.inl ⟨_,_,rfl,g⟩))

theorem makeClear (g : Absent (refs (Prov (row I))) p x) : Clear I p x :=
  close (finite I) (.inl (.inr (.inl ⟨_,_,rfl,g⟩)))

theorem makeSelf (g : Replace (refs (Prov (row I))) p x x p) :
    Prov (row I) (H.pack 2 [p,x,x,p]) :=
  close (finite I) (.inl (.inr (.inr (.inl ⟨_,_,_,_,rfl,g⟩))))

omit [IsPA M] [Ops M] in
private theorem unchanged (x y : M) : Change x x y y := by
  by_cases e : y = x
  · exact .inl ⟨e,e⟩
  · exact .inr ⟨e,rfl⟩

theorem typedEq (I : SchemeData M) (x y : M) : Typed I (equal x y) := by
  refine ⟨fun h k => makeWF (.inl ⟨x,y,.inl rfl,lt_trans (left_lt 0 x y) k,
    lt_trans (right_lt 0 x y) k⟩),?_⟩
  intro z
  exact makeSelf (.inr (.inl ⟨x,y,x,y,unchanged z x,unchanged z y,.inl ⟨rfl,rfl⟩⟩))

theorem typedMem (I : SchemeData M) (x y : M) : Typed I (member x y) := by
  refine ⟨fun h k => makeWF (.inl ⟨x,y,.inr rfl,lt_trans (left_lt 1 x y) k,
    lt_trans (right_lt 1 x y) k⟩),?_⟩
  intro z
  exact makeSelf (.inr (.inl ⟨x,y,x,y,unchanged z x,unchanged z y,.inr ⟨rfl,rfl⟩⟩))

theorem Typed.neg (a : Typed I p) : Typed I (negS p) :=
  ⟨fun h k => makeWF (.inr (.inl ⟨p,rfl,a.1 h (lt_trans (child_lt p) k)⟩)),
    fun x => makeSelf (.inr (.inr (.inl ⟨p,p,rfl,rfl,a.2 x⟩)))⟩

theorem Typed.imp (a : Typed I p) (b : Typed I q) : Typed I (impS p q) :=
  ⟨fun h k => makeWF (.inr (.inr (.inl ⟨p,q,rfl,
    a.1 h (lt_trans (left_lt 3 p q) k),b.1 h (lt_trans (right_lt 3 p q) k)⟩))),
    fun x => makeSelf (.inr (.inr (.inr (.inl ⟨p,q,p,q,rfl,rfl,a.2 x,b.2 x⟩))))⟩

theorem bound (I : SchemeData M) (x p : M) : Clear I (allS x p) x :=
  makeClear (.inr (.inr (.inr ⟨x,p,rfl,.inl rfl⟩)))

theorem Typed.all (a : Typed I p) (x : M) : Typed I (allS x p) := by
  refine ⟨fun h k => makeWF (.inr (.inr (.inr ⟨x,p,rfl,
    lt_trans (left_lt 4 x p) k,a.1 h (lt_trans (right_lt 4 x p) k)⟩))),?_⟩
  intro y
  by_cases xy : x = y
  · subst y
    exact makeSelf (.inl ⟨bound I x p,rfl⟩)
  exact makeSelf (.inr (.inr (.inr (.inr ⟨x,p,p,rfl,rfl,xy,xy,a.2 y⟩))))

theorem Typed.and (a : Typed I p) (b : Typed I q) : Typed I (andS p q) := (a.imp b.neg).neg
theorem Typed.or (a : Typed I p) (b : Typed I q) : Typed I (orS p q) := a.neg.imp b
theorem Typed.iff (a : Typed I p) (b : Typed I q) : Typed I (iffS p q) :=
  (a.imp b).and (b.imp a)
theorem Typed.ex (a : Typed I p) (x : M) : Typed I (exS x p) := (a.neg.all x).neg

theorem clearEq (I : SchemeData M) (a : x ≠ z) (b : y ≠ z) : Clear I (equal x y) z :=
  makeClear (.inl ⟨x,y,.inl rfl,a,b⟩)
theorem clearMem (I : SchemeData M) (a : x ≠ z) (b : y ≠ z) : Clear I (member x y) z :=
  makeClear (.inl ⟨x,y,.inr rfl,a,b⟩)
theorem Clear.neg (a : Clear I p z) : Clear I (negS p) z :=
  makeClear (.inr (.inl ⟨p,rfl,a⟩))
theorem Clear.imp (a : Clear I p z) (b : Clear I q z) : Clear I (impS p q) z :=
  makeClear (.inr (.inr (.inl ⟨p,q,rfl,a,b⟩)))
theorem Clear.all (a : Clear I p z) (x : M) : Clear I (allS x p) z :=
  makeClear (.inr (.inr (.inr ⟨x,p,rfl,.inr a⟩)))
theorem Clear.and (a : Clear I p z) (b : Clear I q z) : Clear I (andS p q) z :=
  (a.imp b.neg).neg
theorem Clear.or (a : Clear I p z) (b : Clear I q z) : Clear I (orS p q) z := a.neg.imp b
theorem Clear.iff (a : Clear I p z) (b : Clear I q z) : Clear I (iffS p q) z :=
  (a.imp b).and (b.imp a)
theorem Clear.ex (a : Clear I p z) (x : M) : Clear I (exS x p) z := (a.neg.all x).neg

theorem typedSucc (I : SchemeData M) (y x : M) : Typed I (succAt y x) :=
  ((typedMem I (num 2) x).iff ((typedMem I (num 2) y).or (typedEq I (num 2) y))).all _

theorem clearSucc (I : SchemeData M) (a : y ≠ z) (b : x ≠ z) : Clear I (succAt y x) z := by
  by_cases eq : num 2 = z
  · subst z
    exact bound I _ _
  exact ((clearMem I eq b).iff ((clearMem I eq a).or (clearEq I eq a))).all _

theorem unaryZero (I : SchemeData M) (x : M) : Unary I x (emptyAt x) := by
  refine ⟨(typedMem I (num 2) x).neg.all _,?_⟩
  intro z ne
  by_cases eq : num 2 = z
  · subst z
    exact bound I _ _
  exact (clearMem I eq (Ne.symm ne)).neg.all _

theorem Unary.next (a : Unary I y p) (x : M) : Unary I x (advance y x p) := by
  refine ⟨(a.1.and (typedSucc I y x)).ex y,?_⟩
  intro z ne
  by_cases eq : y = z
  · subst z
    exact (bound I y _).neg
  exact ((a.2 z (Ne.symm eq)).and (clearSucc I eq (Ne.symm ne))).ex y

#print axioms Unary.next
end LTF.HUGE.Rows
