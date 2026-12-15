import LTF.CHOICE.CodeSafe

/-! An iteration history is a graph on ordinals, with eight entries per
row. All parameters, including both parts of the forcing order, are
objects of the set structure. -/
namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop}
  {a b c d e f g h s t : X} {i j k l m n p q u v : Nat}

def Block (r : X → X → Prop) (z a b c d : X) :=
  ∃ x y, OP r a b x ∧ OP r c d y ∧ OP r x y z

def Entry (r : X → X → Prop) (z γ d ν k l pool b g : X) :=
  ∃ x y, Block r x γ d ν k ∧ Block r y l pool b g ∧ OP r x y z

def Fields (r : X → X → Prop) (S i γ d ν k l pool b g : X) :=
  ∃ z, Reads r S i z ∧ Entry r z γ d ν k l pool b g

theorem Coded.block : Coded (fun r a => Block r (a i) (a j) (a k) (a l) (a m)) := by
  unfold Block
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.op (Coded.both Coded.op Coded.op)

theorem Coded.entry :
    Coded (fun r a => Entry r (a i) (a j) (a k) (a l) (a m) (a n) (a p) (a q) (a u)) := by
  unfold Entry
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.block (Coded.both Coded.block Coded.op)

theorem Coded.fields : Coded (fun r a =>
    Fields r (a i) (a j) (a k) (a l) (a m) (a n) (a p) (a q) (a u) (a v)) := by
  unfold Fields
  apply Coded.ex
  exact Coded.both Coded.reads Coded.entry

theorem blockExists (B : Base r) (a b c d : X) : ∃ x, Block r x a b c d := by
  obtain ⟨x,t⟩ := B.rows.op a b
  obtain ⟨y,u⟩ := B.rows.op c d
  obtain ⟨z,v⟩ := B.rows.op x y
  exact ⟨z,x,y,t,u,v⟩

theorem entryExists (B : Base r) (a b c d e f g h : X) : ∃ x, Entry r x a b c d e f g h := by
  obtain ⟨x,t⟩ := blockExists B a b c d
  obtain ⟨y,u⟩ := blockExists B e f g h
  obtain ⟨z,v⟩ := B.rows.op x y
  exact ⟨z,x,y,t,u,v⟩

theorem Block.eq (B : Base r) (u : Block r s a b c d) (v : Block r t a b c d) : s = t := by
  obtain ⟨x,y,w,l,k⟩ := u
  obtain ⟨j,p,m,n,q⟩ := v
  rw [B.toSets.pairEq w m,B.toSets.pairEq l n] at k
  exact B.toSets.pairEq k q

theorem Entry.eq (B : Base r) (u : Entry r s a b c d e f g h) (v : Entry r t a b c d e f g h) :
    s = t := by
  obtain ⟨x,y,w,l,k⟩ := u
  obtain ⟨j,p,m,n,q⟩ := v
  rw [w.eq B m,l.eq B n] at k
  exact B.toSets.pairEq k q

variable {a' b' c' d' e' f' g' h' : X}

theorem Block.unique (u : Block r s a b c d) (v : Block r s a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨x,y,w,l,k⟩ := u
  obtain ⟨j,p,m,n,q⟩ := v
  obtain ⟨rfl,rfl⟩ := op_unique k q
  exact ⟨(op_unique w m).1,(op_unique w m).2,op_unique l n⟩

theorem Entry.unique (u : Entry r s a b c d e f g h) (v : Entry r s a' b' c' d' e' f' g' h') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' := by
  obtain ⟨x,y,w,l,k⟩ := u
  obtain ⟨j,p,m,n,q⟩ := v
  obtain ⟨rfl,rfl⟩ := op_unique k q
  obtain ⟨p₁,p₂,p₃,p₄⟩ := w.unique m
  exact ⟨p₁,p₂,p₃,p₄,l.unique n⟩

theorem Fields.unique (u : Fields r s t a b c d e f g h)
    (v : Fields r s t a' b' c' d' e' f' g' h')
    (one : ∀ x y, Reads r s t x → Reads r s t y → x = y) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' := by
  obtain ⟨x,rx,i⟩ := u
  obtain ⟨y,ry,j⟩ := v
  rw [one x y rx ry] at i
  exact i.unique j

#print axioms Fields.unique
end LTF.CHOICE.Syntax
