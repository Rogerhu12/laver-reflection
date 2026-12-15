import LTF.HUGE.Quantifiers
import LTF.HUGE.NumeralScope

/-! Move the outer successor constraint from the numeral to the
fixed body. The two adjacent variables are exchanged by quantifier
rules, not by identifying a numeral code with the number it denotes. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.B.FromTape.Source
variable {M : Type} [Ops M] [IsPA M] {I : SchemeData M}
  {a c x y : M}

def previous (x y c : M) := exS x (andS (succAt y x) c)

theorem Unary.previous (h : Unary I x c) (y : M) : Unary I y (Rows.previous x y c) := by
  refine ⟨((typedSucc I y x).and h.1).ex x,?_⟩
  intro z ne
  by_cases eq : x = z
  · subst z
    exact (bound I x _).neg
  exact ((clearSucc I (Ne.symm ne) eq).and (h.2 z (Ne.symm eq))).ex x

namespace Local

theorem exchange (xy : y ≠ x) (ha : Unary I y a) (hc : Unary I x c) :
    Local I [exS x (andS (advance y x a) c)] (exS y (andS a (previous x y c))) := by
  let D := andS a (succAt y x)
  let F := exS y (andS a (previous x y c))
  have ws := typedSucc I y x
  have wd : Typed I D := ha.1.and ws
  have we := (wd.ex y).and hc.1
  have old : Local I [c,D] (andS a (succAt y x)) := .weak _ (.hyp wd)
  have inside : Local I [c,D] (previous x y c) :=
    ((old.right ha.1 ws).pair (.hyp hc.1)).some x
  have new : Local I [c,D] F := ((old.left ha.1 ws).pair inside).some y
  have clearY : Clear I F y := (bound I y _).neg
  have clearX : Clear I F x :=
    ((ha.2 x (Ne.symm xy)).and ((hc.previous y).2 x (Ne.symm xy))).ex y
  have atY : Local I [andS (exS y D) c] (impS (exS y D) (impS c F)) :=
    useSome y (discharge hc.1 new) wd ((hc.2 y xy).imp clearY)
  have start : Local I [andS (exS y D) c] (andS (exS y D) c) := .hyp we
  have onward := atY.app (start.left (wd.ex y) hc.1) (hc.1.imp new.form)
  have atX := onward.app (start.right (wd.ex y) hc.1) new.form
  have last : Local I [exS x (andS (exS y D) c)] (impS (exS x (andS (exS y D) c)) F) :=
    useSome x atX we clearX
  exact last.app (.hyp (we.ex x)) new.form

/-- Use an implication with a free predecessor at a positive row.
The predecessor has no occurrence in either fixed body. -/
theorem positive {b : M} (xy : y ≠ x) (ha : Unary I y a)
    (hb : Unary I x b) (hc : Unary I x c)
    (p : TheoremAt I (impS (succAt y x) (impS b c))) :
    Local I [advance y x a] (impS b c) := by
  have ws := typedSucc I y x
  have wt := ha.1.and ws
  have w := hb.1.imp hc.1
  have src : Local I [andS a (succAt y x)] (andS a (succAt y x)) := .hyp wt
  have h : Local I [andS a (succAt y x)] (impS b c) :=
    (Local.leaf (ws.imp w) p).app (src.right ha.1 ws) w
  have bridge : Local I [advance y x a] (impS (advance y x a) (impS b c)) :=
    useSome y h wt ((hb.2 y xy).imp (hc.2 y xy))
  exact bridge.app (.hyp (wt.ex y)) w

#print axioms positive
#print axioms exchange
end Local
end LTF.HUGE.Rows
