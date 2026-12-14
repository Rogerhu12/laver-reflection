import LTF.TOP3.NameEmpty
import LTF.TOP3.SepLast

/-! One fixed separation instance. Its parameters test two
successive nonempty sets without a membership-maximal element. -/
namespace LTF.TOP3.Sep
open LTF.A.Model LTF.LA2.Checker LTF.TOP3.Command
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M]

def rise (a r t : M) :=
  quant r (arrow (holds r a) (existsC t (conj (holds t a) (holds r t))))

def cascade (j k a r t : M) :=
  conj (holds j k) (conj (holds k a) (conj (rise k r t) (rise a r t)))

def filterAt (x j k a r t : M) := conj (opposite (equal x j)) (cascade j k a r t)
def body (x j k a r t d b : M) :=
  iffC (holds x b) (conj (holds x d) (filterAt x j k a r t))
def filterCode (x j k a r t d b : M) :=
  quant a (quant k (quant j (quant d (existsC b (quant x (body x j k a r t d b))))))

open LTF.B.ZFHelpers
def rising (a r t : Nat) : B.Fm :=
  .all r (.imp (.mem r a) (exF t (andF (.mem t a) (.mem r t))))

def predicate (x j k a r t : Nat) : B.Fm :=
  andF (.neg (.eq x j)) (andF (.mem j k) (andF (.mem k a)
    (andF (rising k r t) (rising a r t))))

def expanded (x j k a r t d b : Nat) : B.Fm :=
  .all a (.all k (.all j (.all d (exF b (.all x
    (iffF (.mem x b) (andF (.mem x d) (predicate x j k a r t))))))))

def instanceZF := B.ZAx.sep (predicate 0 1 2 3 4 5)
def coded (M : Type) [Ops M] := filterCode (num 0 : M) (num 1) (num 2) (num 3)
  (num 4) (num 5) (num 8) (num 9)

variable [IsPA M]

private theorem atomEq (i j : Nat) :
    (num (B.Fm.eq i j).code : M) = equal (num i) (num j) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem atomMem (i j : Nat) :
    (num (B.Fm.mem i j).code : M) = holds (num i) (num j) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem negCode (p : B.Fm) :
    (num (B.Fm.neg p).code : M) = opposite (num p.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem impCode (p q : B.Fm) :
    (num (B.Fm.imp p q).code : M) = arrow (num p.code) (num q.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem allCode (i : Nat) (p : B.Fm) :
    (num (B.Fm.all i p).code : M) = quant (num i) (num p.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem exCode (i : Nat) (p : B.Fm) :
    (num (exF i p).code : M) = existsC (num i) (num p.code) := by
  rw [exF,negCode,allCode,negCode] <;> rfl

private theorem bothCode (p q : B.Fm) :
    (num (andF p q).code : M) = conj (num p.code) (num q.code) := by
  rw [andF,negCode,impCode,negCode] <;> rfl

private theorem equivCode (p q : B.Fm) :
    (num (iffF p q).code : M) = iffC (num p.code) (num q.code) := by
  rw [iffF,bothCode,impCode,impCode] <;> rfl

private theorem upCode (a r t : Nat) :
    (num (rising a r t).code : M) = rise (num a) (num r) (num t) := by
  simp only [rising,allCode,impCode,exCode,bothCode,atomMem,rise]

private theorem predCode (x j k a r t : Nat) :
    (num (predicate x j k a r t).code : M) =
      filterAt (num x) (num j) (num k) (num a) (num r) (num t) := by
  simp only [predicate,bothCode,negCode,atomEq,atomMem,upCode,filterAt,cascade]

private theorem raw (x j k a r t d b : Nat) :
    (num (expanded x j k a r t d b).code : M) =
      filterCode (num x) (num j) (num k) (num a) (num r) (num t) (num d) (num b) := by
  simp only [expanded,allCode,exCode,equivCode,bothCode,atomMem,predCode,filterCode,body]

theorem label : (num instanceZF.form.code : M) = coded M := by
  have e : instanceZF.form = expanded 0 1 2 3 4 5 8 9 := rfl
  exact (congrArg (fun a : B.Fm => (num a.code : M)) e).trans (raw 0 1 2 3 4 5 8 9)

theorem distinct {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b :=
  fun e => h (num_inj.mp e)

#print axioms label
end LTF.TOP3.Sep
