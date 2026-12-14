import LTF.TOP3.OrbitLogic
import LTF.TOP3.EnvEdit

/-! Atomic commands on the actual internal assignment graph. A
membership test may see the first coordinate as well as the two
object labels. Only this test needs a row action hypothesis. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b i j x k q v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Finite P b} {m : M → M → M → Prop}

def atom (L : Series T h H l) (d b : M) (m : M → M → M → Prop) (c z : M) :=
  ∃ i j x, z = addr i j x ∧
  ((∃ k q w, c = equal k q ∧ At d b x k w ∧ At d b x q w) ∨
   (∃ k q u y w, c = LTF.H.pack 1 [k,q] ∧ Coord L i j (num 0) u ∧
      At d b x k y ∧ At d b x q w ∧ m u y w))

private theorem splitAtom {k q i j : M} {a b : Nat}
    (g : LTF.H.pack a [k,q] = LTF.H.pack b [i,j]) : a = b ∧ k = i ∧ q = j :=
  ⟨num_inj.mp (pair_inj g).1,(pair_inj (pair_inj g).2).1,
    (pair_inj (pair_inj (pair_inj g).2).2).1⟩

private theorem noChild {a : Nat} (ha : a < 2) (k q : M) :
    ¬ Height.Nonleaf (LTF.H.pack a [k,q]) := by
  rintro (⟨_,g⟩|⟨_,_,g⟩|⟨_,_,g⟩)
  · have h : a = 2 := num_inj.mp (pair_inj g).1
    omega
  · have h : a = 3 := num_inj.mp (pair_inj g).1
    omega
  · have h : a = 4 := num_inj.mp (pair_inj g).1
    omega

theorem eqAtom (L : Series T h H l) (d b : M) (m : M → M → M → Prop)
    (i j x k q : M) :
    atom L d b m (equal k q) (addr i j x) ↔ ∃ w, At d b x k w ∧ At d b x q w := by
  constructor
  · rintro ⟨i',j',x',a,v⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj a
    rcases v with ⟨k',q',w,f,z⟩|⟨_,_,_,_,_,f,_⟩
    · obtain ⟨_,rfl,rfl⟩ := splitAtom (a := 0) (b := 0) f
      exact ⟨_,z⟩
    · exact ((show (0 : Nat) ≠ 1 by decide) (num_inj.mp (pair_inj f).1)).elim
  · rintro ⟨w,z⟩
    exact ⟨_,_,_,rfl,.inl ⟨k,q,w,rfl,z⟩⟩

theorem memAtom (L : Series T h H l) (d b : M) (m : M → M → M → Prop)
    (i j x k q : M) (row : Row T h j) :
    atom L d b m (LTF.H.pack 1 [k,q]) (addr i j x) ↔
      ∃ y z, At d b x k y ∧ At d b x q z ∧ m (T.action j (L.col i (num 0))) y z := by
  constructor
  · rintro ⟨i',j',x',a,v⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj a
    rcases v with ⟨_,_,_,f,_⟩|⟨k',q',u,y,w,f,⟨_,rfl⟩,z⟩
    · exact ((show (1 : Nat) ≠ 0 by decide) (num_inj.mp (pair_inj f).1)).elim
    · obtain ⟨_,rfl,rfl⟩ := splitAtom f
      exact ⟨_,_,z⟩
  · rintro ⟨y,z,u⟩
    exact ⟨_,_,_,rfl,.inr ⟨k,q,_,y,z,rfl,⟨row.small,rfl⟩,u⟩⟩

theorem eqAt (g : Command.Good L (edit p d) (atom L d b m) v d)
    (hc : lt (equal k q) d) (f : Active L (slots p d) (depth (equal k q)) i j x) :
    Pos v (equal k q) (addr i j x) ↔ ∃ w, At d b x k w ∧ At d b x q w :=
  (g.atLeaf hc (noChild (a := 0) (by decide) k q) f).trans (eqAtom ..)

theorem memAt (g : Command.Good L (edit p d) (atom L d b m) v d)
    (hc : lt (LTF.H.pack 1 [k,q]) d)
    (f : Active L (slots p d) (depth (LTF.H.pack 1 [k,q])) i j x) :
    Pos v (LTF.H.pack 1 [k,q]) (addr i j x) ↔
      ∃ y z, At d b x k y ∧ At d b x q z ∧ m (T.action j (L.col i (num 0))) y z :=
  (g.atLeaf hc (noChild (a := 1) (by decide) k q) f).trans
    (memAtom _ _ _ _ _ _ _ _ _ f.2.1)

theorem atomDef {X : M} (c : Chain T h H l X) (d b : M)
    (u : Definable₄ (fun a y z (_ : M) => m a y z)) : Definable₂ (atom c.series d b m) := by
  unfold Definable₂ atom addr equal LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply dpAt
    | apply app₄ u (l := fun _ => (num 0 : M))
    | apply app₄ (coordDef c)
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

#print axioms atomDef
#print axioms memAt
end LTF.TOP3.Command.Env
