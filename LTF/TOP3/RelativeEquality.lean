import LTF.TOP3.RelativeTrace

/-! Equality rejects a witnessed difference of membership signs.
The definition is symmetric, including for arguments whose members
can be presented by more than one name. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X : Type} [Ops M] [IsPA M] {s t h H l n r j x y z a b : M} {T : Table s t}
  {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}

def duo (P : Slots T h M) : Slots T h (M × M) where
  ok u d := P.ok u d.1 ∧ P.ok u d.2
  push j d := (P.push j d.1,P.push j d.2)
  extend g a v := ⟨P.extend g.1 a v,P.extend g.2 a v⟩
  valid g a v := ⟨P.valid g.1 a v,P.valid g.2 a v⟩
  unit g := Prod.ext (P.unit g.1) (P.unit g.2)
  mul g a b c m := Prod.ext (P.mul g.1 a b c m) (P.mul g.2 a b c m)
  fixed g a := Prod.ext (P.fixed g.1 a) (P.fixed g.2 a)

abbrev Relation (P : Slots T h M) (r : M) := Prefix (duo P) r

variable (A : Relation P r)

def miss (A : Relation P r) (C : M → M) (x y : M) :=
  ∃ z, P.ok (C (num 0)) z ∧ A.holds (z,x) C ∧ A.deny.holds (z,y) C

theorem missMove (g : Front s h (S r) C) (a : P.ok (C (num 0)) x)
    (b : P.ok (C (num 0)) y) (w : Row T h j) (m : lt (T.action j (C (S r))) s)
    (h : miss A C x y) : miss A (image T j C) (P.push j x) (P.push j y) := by
  obtain ⟨z,o,p,v⟩ := h
  have t := le_of_lt (lt_succ_self r)
  exact ⟨P.push j z,P.valid o w ((g.map m).bound (zero_le _)),
    A.move (x := (z,x)) (g.cut t) ⟨o,a⟩ w ((g.map m).bound t) p,A.deny.move (x := (z,y)) g ⟨o,b⟩ w m v⟩

theorem missRaise (g : Front s h (S r) C) (f : Front s h (S r) D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (eq : ∀ i, lt i (S r) → C i = D i) (k : le (C (S r)) (D (S r)))
    (h : miss A C x y) : miss A D x y := by
  obtain ⟨z,o,p,v⟩ := h
  have t := le_of_lt (lt_succ_self r)
  exact ⟨z,by rw [← eq _ (zero_lt_succ _)]; exact o,
    A.congr (x := (z,x)) (g.cut t) (f.cut t) ⟨o,a⟩ (fun i h => eq i (lt_succ.mpr h)) p,
    A.deny.raise (x := (z,y)) g f ⟨o,b⟩ eq k v⟩

def differs (A : Relation P r) : Relation P (S r) where
  holds d C := miss A C d.1 d.2 ∨ miss A C d.2 d.1
  move g o w m a :=
    a.imp (missMove A g o.1 o.2 w m) (missMove A g o.2 o.1 w m)
  raise f g o e z a :=
    a.imp (missRaise A f g o.1 o.2 e z) (missRaise A f g o.2 o.1 e z)

def same (A : Relation P r) : Relation P (S (S r)) := (differs A).deny

theorem sameSymm (e : (same A).holds (x,y) C) : (same A).holds (y,x) C :=
  fun j w k z => e j w k (Or.elim z Or.inr Or.inl)

theorem sameRefl (g : Front s h (S (S r)) C) (o : P.ok (C (num 0)) x) :
    (same A).holds (x,x) C := by
  intro j w k no
  have f := (g.map k).cut (le_of_lt (lt_succ_self _))
  have t := P.valid o w (f.bound (zero_le _))
  have bad : ¬ miss A (image T j C) (P.push j x) (P.push j x) := by
    rintro ⟨z,l,a,b⟩
    exact A.clash (x := (z,P.push j x)) f ⟨l,t⟩ a b
  exact Or.elim no bad bad

theorem noMiss (g : Front s h (S (S r)) C) (a : P.ok (C (num 0)) x)
    (b : P.ok (C (num 0)) y) (e : (same A).holds (x,y) C) : ¬ miss A C x y :=
  fun q => (differs A).clash (x := (x,y)) g ⟨a,b⟩ (.inl q) e

#print axioms sameRefl
end LTF.TOP3.Command.Relative
