import LTF.TOP3.RelativeBox

/-! Reading a binary relation from its ordinary one-slot addresses.
The dictionary includes rows active only through the queried rank. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Assembly
variable {U V : M → Prop} {A B : Relation P r} {X : M}

noncomputable def packed (A : Relation P r) : Prefix (box P) r where
  holds z C := ∃ x y, z = pair x y ∧ A.holds (x,y) C
  move := by
    rintro C z j f ⟨x,y,rfl,a,b⟩ w q ⟨c,d,e,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact ⟨_,_,pushPair ..,A.move (x := (x,y)) f ⟨a,b⟩ w q t⟩
  raise := by
    rintro C D z f g ⟨x,y,rfl,a,b⟩ e q ⟨c,d,w,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj w
    exact ⟨_,_,rfl,A.raise (x := (x,y)) f g ⟨a,b⟩ e q t⟩

theorem packedPair : (packed A).holds (pair x y) C ↔ A.holds (x,y) C := by
  constructor
  · rintro ⟨a,b,e,f⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact f
  exact fun t => ⟨_,_,rfl,t⟩

theorem activePair (a : Active L P r i j x) (d : Active L P r i j y) :
    Active L (box P) r i j (pair x y) :=
  ⟨a.1,a.2.1,a.2.2.1,_,_,rfl,a.2.2.2,d.2.2.2⟩

def Reads (L : Series T h H l) (A : Relation P r) (U : M → Prop) :=
  ∀ ⦃i j x y⦄, Active L P r i j x → Active L P r i j y →
    (U (addr i j (pair x y)) ↔ A.holds (x,y) (image T j (L.col i)))

theorem Reads.rep (d : Reads L A U) : Rep L (packed A) U := by
  rintro i j _ ⟨l,w,z,x,y,rfl,a,b⟩
  exact (d ⟨l,w,z,a⟩ ⟨l,w,z,b⟩).trans packedPair.symm

theorem Reads.deny (d : Reads L A U) (k : le (S r) H) :
    Reads L A.deny (Denied L (box P) (S r) U) := by
  intro i j x y a b
  refine ((d.rep.deny k) (activePair a b)).trans ?_
  constructor
  · intro no p w q hit
    apply no p w q
    change (packed A).holds (pushed P p (pair x y)) _
    rw [pushPair]
    exact packedPair.mpr hit
  intro no p w q hit
  apply no p w q
  change (packed A).holds (pushed P p (pair x y)) _ at hit
  rw [pushPair] at hit
  exact packedPair.mp hit

noncomputable def fromBits (L : Series T h H l) (P : Slots T h M)
    (l : le r H) (U : M → Prop) : Relation P r where
  holds d C := (hull L (box P) l U).holds (pair d.1 d.2) C
  move := by
    intro C x j f o w b yes
    have t := (hull L (box P) l U).move (x := pair x.1 x.2) f
      ⟨_,_,rfl,o.1,o.2⟩ w b yes
    change (hull L (box P) l U).holds (pushed P j (pair x.1 x.2)) _ at t
    rw [pushPair] at t
    exact t
  raise := by
    intro C D x f g o e q yes
    exact (hull L (box P) l U).raise (x := pair x.1 x.2) f g ⟨_,_,rfl,o.1,o.2⟩ e q yes

theorem fromClosed (t : Closed L (box P) r U) (k : le r H) :
    Reads L (fromBits L P k U) U := by
  intro i j x y a b
  exact t.rep k (activePair a b)

theorem Reads.change (d : Reads L A U)
    (e : ∀ z, Admits L (box P) r z → (V z ↔ U z)) : Reads L A V := by
  intro i j x y a b
  exact (e _ ⟨_,_,_,rfl,activePair a b⟩).trans (d a b)

#print axioms Reads.deny
#print axioms fromClosed
end Assembly
end LTF.TOP3.Command.Relative
