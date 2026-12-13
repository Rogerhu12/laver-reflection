import LTF.B.FromTape.ChangeNames
import LTF.B.FromTape.Restore
import LTF.B.FromTape.GuardLift

/-! The implementation uses ∃x (x = t ∧ a) to pass a temporary t
to a graph with an input slot x. Derive both directions of this
conversion for arbitrary internal graphs. -/
namespace LTF.B.FromTape
open LTF.A.Model
open Source (equal negS impS andS exS Change)
open Fresh (Shift definableShift)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] [IsPA M] {x t a b : M}

theorem Fresh.Shift.changeNames (p : Shift x t a b) : ChangeNames x t a b := by
  refine ⟨Shift x t,⟨definableShift x t,?_⟩,p⟩
  intro n q g
  obtain ⟨lt',_,_,s⟩ := g.view
  rcases s with h|h|h|⟨i,u,v,rfl,rfl,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · have hi : lt i t := lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) lt'
    exact .inr (.inr (.inr ⟨i,u,v,rfl,rfl,h.imp id
      (fun w => ⟨w.1,w.2,fun e => (lt_irrefl t (e ▸ hi)).elim⟩)⟩))

private theorem noOld {i u : M} (e : x ≠ t) (p : Change x t i u) : u ≠ x := by
  rcases p with ⟨_,rfl⟩|⟨h,rfl⟩
  · exact e.symm
  · exact h

theorem ChangeNames.freshNeg (p : ChangeNames x t a b) (e : x ≠ t) :
    FreshFor x (negS b) := by
  obtain ⟨R,⟨dr,step⟩,r⟩ := p
  refine Absence.noFree (x := x) (A := fun n => n = negS b ∨ ∃ m, R m n)
    ⟨by definable,?_⟩ (.inl rfl)
  rintro n (rfl|⟨m,g⟩)
  · exact .inr (.inl ⟨b,rfl,.inr ⟨a,r⟩⟩)
  rcases step m n g with ⟨i,j,u,v,hi,hj,h⟩|⟨i,j,_,k,h⟩|
    ⟨i,j,u,v,_,k,h,s⟩|⟨i,u,v,_,k,h⟩
  · exact .inl ⟨u,v,h.imp And.right And.right,noOld e hi,noOld e hj⟩
  · exact .inr (.inl ⟨j,k,.inr ⟨i,h⟩⟩)
  · exact .inr (.inr (.inl ⟨u,v,k,.inr ⟨i,h⟩,.inr ⟨j,s⟩⟩))
  · exact .inr (.inr (.inr ⟨i,v,k,h.imp And.left (fun w => .inr ⟨u,w.2.1⟩)⟩))

theorem ChangeNames.localize (p : ChangeNames x t a b) (ne : x ≠ t)
    (wa : Formed a) (wb : Formed b) :
    Pad.Both b (exS x (andS (equal x t) a)) := by
  have e := Syntax.eqF x t
  have old := Syntax.conj e wa
  constructor
  · have cross : ChangeNames x t (equal x t) (equal t t) :=
      ChangeNames.eqF (.inl ⟨rfl,rfl⟩) (.inr ⟨ne.symm,rfl⟩)
    have et := Syntax.eqF t t
    have w := Syntax.conj et wb
    have q : Local [b] (equal t t) := .leaf et (Prov.ax (Logical.reflRule t) et)
    have first : Implies b (andS (equal t t) b) :=
      ⟨wb,w,(Local.discharge wb (q.combine (.hyp wb))).closed⟩
    have introNeg : Implies (andS (equal t t) b) (negS (negS (andS (equal t t) b))) :=
      ⟨w,Syntax.neg (Syntax.neg w),(Local.dni w).closed⟩
    have last := (cross.conj p).neg.rename.specialize (Syntax.neg old) (Syntax.neg w)
    exact (first.trans introNeg).trans last.neg
  · have check := p.rename
    have ax := Logical.replaceRule (WellFormed.fromForm wa) check.1 check.2
    have v := Syntax.imp e (Syntax.imp wa wb)
    have use : Local [equal x t,negS b] (impS a b) :=
      .mp (.leaf v (Prov.ax ax v)) (.hyp e)
    have contra : Local [negS b] (impS (equal x t) (negS a)) :=
      Local.discharge e (.mp (Local.turn wa wb use) (.weak _ (.hyp (Syntax.neg wb))))
    have w := Syntax.imp e (Syntax.neg wa)
    have f : Implies (negS b) (negS (andS (equal x t) a)) :=
      ⟨Syntax.neg wb,Syntax.neg old,
        (Local.discharge (Syntax.neg wb) (.mp (Local.dni w) contra)).closed⟩
    exact (f.bindAfter (p.freshNeg ne)).neg.trans (Implies.dne wb)

theorem Fresh.Shift.localize (p : Shift x t a b) (ne : x ≠ t) :
    Pad.Both b (exS x (andS (equal x t) a)) :=
  p.changeNames.localize ne p.view.2.1 p.view.2.2.1

#check Fresh.Shift.localize
#print axioms Fresh.Shift.localize
end LTF.B.FromTape
