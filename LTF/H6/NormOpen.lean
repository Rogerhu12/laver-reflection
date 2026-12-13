import LTF.H6.NormUnique

/-! Opening a normalized quantified expression. Re-normalization at the
updated assignment agrees with direct normalization of the old body.
The argument uses arithmetic induction on the source code. -/
namespace LTF.H6.Norm
open Laver.Arith
open LTF.A.Model
open Aliases (Allowed Adds First)
variable {M : Type} [Ops M] {u v w e r c d a b i j k : M}

def Respects (e r u v : M) := ∀ i j, Allowed u e i j → Allowed v r i j

theorem Respects.more {l : M} (h : Respects e r u v) (f : Adds u i k) (g : Adds v i l) :
    Respects e r k l := by
  rintro x y (rfl|⟨a,b,s⟩)
  · exact .inl rfl
  have left : ¬ bit u x := fun p => a ((f x).mpr (.inl p))
  have right : ¬ bit u y := fun p => b ((f y).mpr (.inl p))
  rcases h x y (.inr ⟨left,right,s⟩) with d|⟨l₁,l₂,z⟩
  · exact .inl d
  · exact .inr ⟨fun p => ((g x).mp p).elim l₁ (fun q => a ((f x).mpr (.inr q))),
      fun p => ((g y).mp p).elim l₂ (fun q => b ((f y).mpr (.inr q))),z⟩

variable [IsPA M]

private theorem compareIndex (h : Respects e r u v) (eq : EqualScope v w)
    (f : First u e i j) (g : First v r i a) (l : First w r j b) : a = b :=
  Aliases.coincide (h i j f.1) g (eq.move l)

theorem collapse (h : Respects e r u v) (eq : EqualScope v w)
    (f : Graph u e c d) (g : Graph v r c a) (l : Graph w r d b) : a = b := by
  let R := fun z => ∀ u v w d a b, Respects e r u v → EqualScope v w →
    Graph u e z d → Graph v r z a → Graph w r d b → a = b
  have dp : Definable R := by
    unfold Definable R Respects EqualScope Allowed Aliases.Same
    repeat' first
      | apply app₄ defGraph
      | apply Assignment.dpLookup
      | apply dp_bit
      | apply dt_const
      | apply dt_var
      | apply dp_not
      | apply dp_imp
      | apply dp_eq
      | apply dp_iff
      | apply dp_and
      | apply dp_or
      | apply dp_ex
      | apply dp_all
  suffices R c from this _ _ _ _ _ _ h eq f g l
  apply strong_induction_on c dp
  intro z ih u v w d a b h eq f g l
  by_cases k : Choice.Constructor z
  · cases k with
    | eq i j =>
      obtain ⟨_,_,rfl,x,y⟩ := f.eq
      obtain ⟨_,_,rfl,m,n⟩ := g.eq
      obtain ⟨_,_,rfl,p,q⟩ := l.eq
      rw [compareIndex h eq x m p,compareIndex h eq y n q]
    | mem i j =>
      obtain ⟨_,_,rfl,x,y⟩ := f.mem
      obtain ⟨_,_,rfl,m,n⟩ := g.mem
      obtain ⟨_,_,rfl,p,q⟩ := l.mem
      rw [compareIndex h eq x m p,compareIndex h eq y n q]
    | neg i =>
      obtain ⟨_,rfl,x⟩ := f.neg
      obtain ⟨_,rfl,m⟩ := g.neg
      obtain ⟨_,rfl,p⟩ := l.neg
      rw [ih i (Choice.negSmall _) _ _ _ _ _ _ h eq x m p]
    | imp i j =>
      obtain ⟨_,_,rfl,x,y⟩ := f.imp
      obtain ⟨_,_,rfl,m,n⟩ := g.imp
      obtain ⟨_,_,rfl,p,q⟩ := l.imp
      rw [ih i (Choice.leftSmall _ _ _) _ _ _ _ _ _ h eq x m p,
        ih j (Choice.rightSmall _ _ _) _ _ _ _ _ _ h eq y n q]
    | all i j =>
      obtain ⟨_,_,rfl,x,y⟩ := f.all
      obtain ⟨_,_,rfl,m,n⟩ := g.all
      obtain ⟨_,_,rfl,p,q⟩ := l.all
      rw [ih j (Choice.rightSmall _ _ _) _ _ _ _ _ _ (h.more x m) (eq.more m p) y n q]
  · have fixed : Graph u e z z := record (empty e) (.inl ⟨k,rfl⟩)
    obtain rfl := unique f fixed
    exact uniform eq g l

/-- The new assignment is the actual update chosen by the quantified
clause. Both normalization runs may use arbitrary certificates. -/
theorem openBinder (h : Choice.Next e i j r) (p : Adds (num 0) i u)
    (f : Graph u e c d) (g : Graph (num 0) r c a) (l : Graph (num 0) r d b) : a = b :=
  collapse (fun _ _ => Aliases.through p h.1) (fun _ => Iff.rfl) f g l

theorem openPA {n : Nat} (e i j r u c d a b : Term n) :
    Proof [] (.imp (Choice.nextF e i j r)
      (.imp (Aliases.addsF (.num 0) i u) (.imp (graphF u e c d)
      (.imp (graphF (.num 0) r c a) (.imp (graphF (.num 0) r d b) (.eq a b)))))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat,Choice.sat_next,sat,Aliases.sat_adds,sat,sat_graph,sat,sat_graph,sat,sat_graph,sat]
  exact openBinder

#print axioms collapse
#print axioms openPA
end LTF.H6.Norm
