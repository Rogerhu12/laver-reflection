import LTF.TOP3.RelativeRead
import LTF.TOP3.ColumnAtoms

/-! Read a rank-one binary relation on the two specified labels of
one internal assignment. Projecting out the rest of the assignment
commutes with the action and with rejection. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Down lowEq lowMem eqRead memRead)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {raw : M → M → M → Prop}

namespace Binary

def query (p : Finite P b) (d x y : M) (A : Relation P (S (num 0))) :
    Prefix (slots p d) (S (num 0)) where
  holds z C := ∃ u v, At d b z x u ∧ At d b z y v ∧ A.holds (u,v) C
  move := by
    rintro C z j f g w m ⟨u,v,c,t,r⟩
    change Good P d b (C (num 0)) z at g
    have k := (f.map m).bound (zero_le _)
    exact ⟨_,_,moved p g w k c,moved p g w k t,A.move (x := (u,v)) f ⟨g.ok c,g.ok t⟩ w m r⟩
  raise := by
    rintro C D z f h g w m ⟨u,v,c,t,r⟩
    change Good P d b (C (num 0)) z at g
    exact ⟨u,v,c,t,A.raise (x := (u,v)) f h ⟨g.ok c,g.ok t⟩ w m r⟩

variable {A : Relation P (S (num 0))} {C : M → M} {z : M}

theorem queryAt (g : Good P d b (C (num 0)) z) (a : At d b z x u) (t : At d b z y v) :
    (query p d x y A).holds z C ↔ A.holds (u,v) C := by
  constructor
  · rintro ⟨w,r,f,h,m⟩
    rwa [g.unique f a,g.unique h t] at m
  exact fun m => ⟨u,v,a,t,m⟩

theorem queryNo (f : Front s h (S (S (num 0))) C)
    (g : Good P d b (C (num 0)) z) (a : At d b z x u) (t : At d b z y v) :
    (query p d x y A).deny.holds z C ↔ A.deny.holds (u,v) C := by
  constructor
  · intro no j w k m
    have l := (f.map k).bound (zero_le _)
    exact no j w k ⟨_,_,moved p g w l a,moved p g w l t,m⟩
  intro no j w k m
  have l := (f.map k).bound (zero_le _)
  apply no j w k
  exact (queryAt (p := p) (C := image T j C) (A := A) (valid p g w l)
    (moved p g w l a) (moved p g w l t)).mp m

def entry (d b : M) (k : Nat) (B : M → M → M → M → Prop) (c r : M) :=
  ∃ i j z x y u v, r = addr i j z ∧ c = LTF.H.pack k [x,y] ∧
    At d b z x u ∧ At d b z y v ∧ B i j u v

omit [IsPA M] in
theorem entryDef {B : M → M → M → M → Prop} (r : Definable₄ B) (d b : M) (k : Nat) :
    Definable₂ (entry d b k B) := by
  unfold Definable₂ entry addr LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply dpAt
    | apply app₄ r
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_const
    | apply dt_var

variable {B : M → M → M → M → Prop} {k q : Nat}

private theorem code (g : LTF.H.pack k [x,y] = LTF.H.pack q [i,j]) :
    k = q ∧ x = i ∧ y = j :=
  ⟨num_inj.mp (pair_inj g).1,(pair_inj (pair_inj g).2).1,
    (pair_inj (pair_inj (pair_inj g).2).2).1⟩

theorem hit : entry d b k B (LTF.H.pack k [x,y]) (addr i j z) ↔
    ∃ u v, At d b z x u ∧ At d b z y v ∧ B i j u v := by
  constructor
  · rintro ⟨i',j',z',x',y',u,v,f,g,t⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj f
    obtain ⟨_,rfl,rfl⟩ := code g
    exact ⟨_,_,t⟩
  rintro ⟨u,v,r⟩
  exact ⟨_,_,_,_,_,u,v,rfl,rfl,r⟩

theorem miss (ne : k ≠ q) : ¬ entry d b k B (LTF.H.pack q [x,y]) z := by
  rintro ⟨_,_,_,_,_,_,_,_,g,_⟩
  exact ne (code g).1.symm

def Displays (L : Series T h H l) (A : Relation P (S (num 0))) (B : M → M → M → M → Prop) :=
  ∀ {i j u v}, Row T h j → (B i j u v ↔ A.holds (u,v) (image T j (L.col i)))

theorem rep (p : Finite P b) (d x y : M) (k : Nat) (f : Displays L A B) :
    Rep L (query p d x y A) (entry d b k B (LTF.H.pack k [x,y])) := by
  intro i j z g
  rw [hit]
  exact exists_congr fun u => exists_congr fun v =>
    and_congr Iff.rfl (and_congr Iff.rfl (f g.2.1))

theorem closed (p : Finite P b) (d c : M) (k : Nat) (f : Displays L A B)
    (hi : le (S (num 0)) H) : Closed L (slots p d) (num 1) (entry d b k B c) := by
  rw [numeral 0]
  intro a z r hit
  have eq : ∃ x y, c = LTF.H.pack k [x,y] := by
    obtain ⟨_,_,_,x,y,_,_,_,g,_⟩ := hit
    exact ⟨x,y,g⟩
  obtain ⟨x,y,rfl⟩ := eq
  exact (rep p d x y k f).closed hi _ _ r hit

#print axioms closed
#print axioms queryNo
end Binary
end LTF.TOP3.Command.Env
