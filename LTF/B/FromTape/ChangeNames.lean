import LTF.B.FromTape.OpenWitness
import LTF.B.FromTape.Replace

/-! A compositional way to supply both raw checks for a substitution.
The destination need not be fresh in the whole source. In particular,
an existing free name may coincide with the destination. -/
namespace LTF.B.FromTape
open LTF.A.Model
open Source (equal member negS impS allS andS exS Change)
variable {M : Type} [Ops M] {x y i j u v a b c d : M}

/-- Store the capture check alongside the replacement graph at each
binder. Projecting to the domain gives the safety invariant. -/
private def GoodStep (x y : M) (R : M → M → Prop) (n q : M) :=
  (∃ i j u v, Change x y i u ∧ Change x y j v ∧
    ((n = equal i j ∧ q = equal u v) ∨ (n = member i j ∧ q = member u v))) ∨
  (∃ a b, n = negS a ∧ q = negS b ∧ R a b) ∨
  (∃ a b c d, n = impS a b ∧ q = impS c d ∧ R a c ∧ R b d) ∨
  (∃ i a b, n = allS i a ∧ q = allS i b ∧
    ((i = x ∧ b = a) ∨ (i ≠ x ∧ R a b ∧ (i = y → FreshFor x a))))

private def Stable (x y : M) (R : M → M → Prop) :=
  Definable₂ R ∧ ∀ n q, R n q → GoodStep x y R n q

def ChangeNames (x y a b : M) := ∃ R, Stable x y R ∧ R a b

namespace ChangeNames

private theorem weaken {R T : M → M → Prop} (h : GoodStep x y R a b)
    (f : ∀ n q, R n q → T n q) : GoodStep x y T a b := by
  rcases h with p|⟨i,j,k,l,p⟩|⟨i,j,k,l,s,t,p,q⟩|⟨i,u,v,k,l,p⟩
  · exact .inl p
  · exact .inr (.inl ⟨i,j,k,l,f _ _ p⟩)
  · exact .inr (.inr (.inl ⟨i,j,k,l,s,t,f _ _ p,f _ _ q⟩))
  · exact .inr (.inr (.inr ⟨i,u,v,k,l,p.imp id (fun g => ⟨g.1,f _ _ g.2.1,g.2.2⟩)⟩))

private theorem extend {R : M → M → Prop} (h : Stable x y R) (e : GoodStep x y R a b) :
    ChangeNames x y a b := by
  refine ⟨fun n q => (n = a ∧ q = b) ∨ R n q,⟨?_,?_⟩,.inl ⟨rfl,rfl⟩⟩
  · have dr := h.1
    definable
  · rintro n q (⟨rfl,rfl⟩|r)
    · exact weaken e (fun _ _ v => .inr v)
    · exact weaken (h.2 n q r) (fun _ _ v => .inr v)

private theorem leaf (h : GoodStep x y (fun _ _ => False) a b) : ChangeNames x y a b := by
  refine ⟨fun n q => n = a ∧ q = b,⟨by definable,?_⟩,rfl,rfl⟩
  rintro n q ⟨rfl,rfl⟩
  exact weaken h (fun _ _ v => v.elim)

theorem eqF (p : Change x y i u) (q : Change x y j v) :
    ChangeNames x y (equal i j) (equal u v) :=
  leaf (.inl ⟨i,j,u,v,p,q,.inl ⟨rfl,rfl⟩⟩)

theorem memF (p : Change x y i u) (q : Change x y j v) :
    ChangeNames x y (member i j) (member u v) :=
  leaf (.inl ⟨i,j,u,v,p,q,.inr ⟨rfl,rfl⟩⟩)

theorem neg (p : ChangeNames x y a b) : ChangeNames x y (negS a) (negS b) := by
  obtain ⟨_,h,r⟩ := p
  exact extend h (.inr (.inl ⟨a,b,rfl,rfl,r⟩))

theorem imp (p : ChangeNames x y a c) (q : ChangeNames x y b d) :
    ChangeNames x y (impS a b) (impS c d) := by
  obtain ⟨R,h,r⟩ := p
  obtain ⟨T,g,s⟩ := q
  refine extend (R := fun n m => R n m ∨ T n m) ⟨?_,?_⟩
    (.inr (.inr (.inl ⟨a,b,c,d,rfl,rfl,.inl r,.inr s⟩)))
  · have dr := h.1
    have dt := g.1
    definable
  · rintro n m (e|e)
    · exact weaken (h.2 n m e) (fun _ _ v => .inl v)
    · exact weaken (g.2 n m e) (fun _ _ v => .inr v)

theorem bound (x y a : M) : ChangeNames x y (allS x a) (allS x a) :=
  leaf (.inr (.inr (.inr ⟨x,a,a,rfl,rfl,.inl ⟨rfl,rfl⟩⟩)))

theorem all (p : ChangeNames x y a b) (hi : i ≠ x) (free : i = y → FreshFor x a) :
    ChangeNames x y (allS i a) (allS i b) := by
  obtain ⟨_,h,r⟩ := p
  exact extend h (.inr (.inr (.inr ⟨i,a,b,rfl,rfl,.inr ⟨hi,r,free⟩⟩)))

theorem conj (p : ChangeNames x y a c) (q : ChangeNames x y b d) :
    ChangeNames x y (andS a b) (andS c d) := (p.imp q.neg).neg

theorem ex (p : ChangeNames x y a b) (hi : i ≠ x) (hy : i ≠ y) :
    ChangeNames x y (exS i a) (exS i b) :=
  (p.neg.all hi (fun e => (hy e).elim)).neg

theorem rename [IsPA M] (p : ChangeNames x y a b) : Rename x y a b := by
  obtain ⟨R,⟨dr,step⟩,r⟩ := p
  have g : Replacement.Graph x y R := by
    refine ⟨dr,?_⟩
    intro n q e
    rcases step n q e with t|t|t|⟨i,u,v,k,l,t⟩
    · exact .inl t
    · exact .inr (.inl t)
    · exact .inr (.inr (.inl t))
    · exact .inr (.inr (.inr ⟨i,u,v,k,l,t.imp id (fun h => ⟨h.1,h.2.1⟩)⟩))
  have s : Absence.Permitted x y (fun n => ∃ q, R n q) := by
    refine ⟨by definable,?_⟩
    rintro n ⟨q,e⟩
    rcases step n q e with ⟨i,j,_,_,_,_,t⟩|⟨i,j,k,_,t⟩|⟨i,j,u,v,k,_,t,w⟩|⟨i,u,v,k,_,t⟩
    · exact .inl ⟨i,j,t.imp And.left And.left⟩
    · exact .inr (.inl ⟨i,k,j,t⟩)
    · exact .inr (.inr (.inl ⟨i,j,k,⟨u,t⟩,⟨v,w⟩⟩))
    · exact .inr (.inr (.inr ⟨i,u,k,t.imp And.left (fun h => ⟨⟨v,h.2.1⟩,h.2.2⟩)⟩))
  exact ⟨s.safe ⟨b,r⟩,g.run r⟩

end ChangeNames
end LTF.B.FromTape
