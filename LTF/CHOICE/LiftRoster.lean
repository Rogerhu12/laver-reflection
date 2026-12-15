import LTF.CHOICE.CodeSafe

/-! The canonical bounded name of a forcing predicate. The formula
for the name is uniform in the base, order graph and name pool. -/
namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {F Q R T : Predicate} {P : Poset r}
  {d ν k l pool b g x n : X} {H : P.Cond → Prop}

def Roster (Q : Predicate) (r : X → X → Prop) (b g d n pool k : X) :=
  ∀ z, r z k ↔ ∃ x p, r x pool ∧ r p b ∧ OP r x p z ∧
    Q r (triple (Syntax.three x d n) b g p)

variable {i j u v w t : Nat}

theorem Coded.six (h : Coded Q) :
    Coded (fun r a => Q r (triple (Syntax.three (a i) (a j) (a u)) (a v) (a w) (a t))) := by
  apply (h.subst (triple (Syntax.three i j u) v w t)).congr
  intro X r a
  apply iff_of_eq
  apply congrArg (Q r)
  funext z
  match z with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem Coded.roster (h : Coded Q) :
    Coded (fun r a => Roster Q r (a i) (a j) (a u) (a v) (a w) (a t)) := by
  unfold Roster
  apply Coded.all
  apply Coded.iff' Coded.mem
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.mem (Coded.both Coded.mem (Coded.both Coded.op h.six))

theorem rosterExists (S : Base r) (h : Coded Q) (b g d n pool : X) :
    ∃ k, Roster Q r b g d n pool k := by
  let A := fun x p => Q r (triple (Syntax.three x d n) b g p)
  have dp : Collapse.Formula r A := by
    intro Γ instScope x p hx hp
    apply h.pure (fun z => triple (Syntax.three (x z) d n) b g (p z))
    intro j
    match j with
    | 0 => exact hp
    | 1 => exact .param b
    | 2 => exact .param g
    | 3 => exact hx
    | 4 => exact .param d
    | _+5 => exact .param n
  obtain ⟨k,m,e⟩ := S.toSets.pack dp pool b
  refine ⟨k,?_⟩
  intro z
  constructor
  · intro a
    obtain ⟨x,p,mx,o⟩ := m z a
    have v := (e x p).mp ⟨z,a,o⟩
    exact ⟨x,p,mx,v.2.1,o,v.2.2⟩
  rintro ⟨x,p,mx,mp,o,t⟩
  obtain ⟨y,k',s⟩ := (e x p).mpr ⟨mx,mp,t⟩
  exact S.toSets.pairEq s o ▸ k'

theorem Roster.unique {k' : X} (h : Roster Q r b g d n pool k)
    (S : Base r) (e : Roster Q r b g d n pool k') : k = k' :=
  S.ext k k' (fun z => (h z).trans (e z).symm)

theorem Roster.eval (h : Roster Q r P.base P.graph d n pool k)
    (u : Interprets F Q) (C : P.Context H) (z : C.Universe) :
    C.mem z (C.eval k) ↔ C.Inside pool z ∧ F C.mem (three z (C.eval d) (C.eval n)) := by
  have read (x : X) : F C.mem (three (C.eval x) (C.eval d) (C.eval n)) ↔
      ∃ p : P.Cond, H p ∧ atName Q P (three x d n) p.val := by
    have e : (fun i => C.eval (three x d n i)) = three (C.eval x) (C.eval d) (C.eval n) := by
      funext j
      match j with
      | 0 | 1 | _+2 => rfl
    rw [← e]
    exact u.truth C _
  constructor
  · intro m
    obtain ⟨x,p,hp,⟨a,q,o⟩,rfl⟩ := (C.entries z k).mp m
    obtain ⟨y,s,my,_,v,t⟩ := (h a).mp q
    obtain ⟨rfl,rfl⟩ := op_unique v o
    exact ⟨⟨_,my,rfl⟩,(read _).mpr ⟨p,hp,t⟩⟩
  rintro ⟨⟨x,mx,rfl⟩,v⟩
  obtain ⟨p,hp,t⟩ := (read _).mp v
  obtain ⟨a,o⟩ := C.rows.op x p.val
  exact (C.entries _ k).mpr ⟨x,p,hp,⟨a,(h _).mpr ⟨x,p.val,mx,p.property,o,t⟩,o⟩,rfl⟩

#print axioms rosterExists
#print axioms Roster.eval
end LTF.CHOICE.Syntax
