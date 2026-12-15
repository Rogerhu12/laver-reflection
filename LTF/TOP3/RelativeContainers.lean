import LTF.TOP3.RelativeTwins

/-! The rank-one comparison of raw members rejects equality here,
even though closing membership under that very comparison gives
the same answers on the two singleton presentations. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows layer members)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n i j x y z a b r u v : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
  {L : Series T h H l} {C : M → M}

variable (R : Rows P raw) (down : Down P raw)

theorem exchange (f : Front s h (S (num 0)) C)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (v : Vacant P raw (C (num 0)) x) (t : Vacant P raw (C (num 0)) y)
    (e : (lowEq R down).holds (z,x) C) : (lowEq R down).holds (z,y) C := by
  intro j w k d
  have m := (f.map k).bound (zero_le _)
  rcases d with ⟨r,o,p,_⟩|⟨r,_,p,_⟩
  · have u := Vacant.move a v w m
    exact e j w k (.inl ⟨r,o,p,fun q g l => u q g l _ _⟩)
  exact t j w m _ _ p

theorem Twins.tests (t : Twins P raw (C (num 0)) x y a b)
    (f : Front s h (S (num 0)) C) (z : M) :
    (lowMem R down).holds (z,a) C ↔ (lowMem R down).holds (z,b) C := by
  have l := f.bound (zero_le _)
  have p := t.left.read f.base l t.ax t.aa
  have q := t.right.read f.base l t.by' t.bb
  constructor
  · rintro ⟨r,g,e⟩
    obtain rfl := (p r).mp g
    exact ⟨y,(q y).mpr rfl,exchange R down f t.ax t.by' t.vx t.vy e⟩
  rintro ⟨r,g,e⟩
  obtain rfl := (q r).mp g
  exact ⟨x,(p x).mpr rfl,exchange R down f t.by' t.ax t.vy t.vx e⟩

theorem Twins.minus (t : Twins P raw (C (num 0)) x y a b)
    (f : Front s h (S (S (num 0))) C) (z : M) :
    (lowMem R down).deny.holds (z,a) C ↔ (lowMem R down).deny.holds (z,b) C := by
  have g (j : M) (w : Row T h j) (k : lt (T.action j (C (S (S (num 0))))) s) :=
    Twins.tests R down (t.move w ((f.map k).bound (zero_le _)))
      ((f.map k).cut (le_of_lt (lt_succ_self _))) (P.push j z)
  exact ⟨fun q j w k a => q j w k ((g j w k).mpr a),
    fun q j w k a => q j w k ((g j w k).mp a)⟩

theorem Twins.reject (t : Twins P raw (C (num 0)) x y a b)
    (f : Front s h (S (S (num 0))) C) :
    (lowEq R down).deny.holds (a,b) C := by
  intro j w k eq
  have g := (f.map k).cut (le_of_lt (lt_succ_self _))
  have n := g.bound (zero_le _)
  have l := t.move w n
  exact noLowMiss R down g l.aa l.bb eq (l.miss g.base n)

def Indistinguishable (E B : Relation P (S (num 0))) (C : M → M) (a b : M) :=
  E.deny.holds (a,b) C ∧
    ∀ z, (B.holds (z,a) C ↔ B.holds (z,b) C) ∧
      (B.deny.holds (z,a) C ↔ B.deny.holds (z,b) C)

theorem Twins.result (t : Twins P raw (C (num 0)) x y a b)
    (f : Front s h (S (S (num 0))) C) :
    Indistinguishable (lowEq R down) (lowMem R down) C a b :=
  ⟨Twins.reject R down t f,fun z =>
    ⟨Twins.tests R down t (f.cut (le_of_lt (lt_succ_self _))) z,Twins.minus R down t f z⟩⟩

#print axioms Twins.result
end LTF.TOP3.Command.Relative
