import LTF.TOP3.OrbitRep

/-! A changing assignment has to be compared on each active prefix
of a row. In particular a row acting on the last coordinate of a
rejection may be saturated on the rest of the full column. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l r i j k q a x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {R : M → M → Prop} {U V U' V' : M → Prop}

def Matches (L : Series T h H l) (P : Slots T h M) (r : M)
    (R : M → M → Prop) (U V : M → Prop) :=
  ∀ i j x y, Active L P r i j x → Active L P r i j y → R x y →
    (U (addr i j x) ↔ V (addr i j y))

def Portable (P : Slots T h M) (R : M → M → Prop) :=
  ∀ j x y, R x y → R (P.push j x) (P.push j y)

theorem Matches.weaken (m : Matches L P r R U V) (b : le a H) (g : le r a) :
    Matches L P a R U V :=
  fun _ _ _ _ f t z => m _ _ _ _ (f.cut b g) (t.cut b g) z

theorem Matches.both (m : Matches L P r R U V) (n : Matches L P r R U' V') :
    Matches L P r R (fun z => U z ∧ U' z) (fun z => V z ∧ V' z) :=
  fun _ _ _ _ f t z => and_congr (m _ _ _ _ f t z) (n _ _ _ _ f t z)

theorem Matches.same (m : Matches L P r R U V)
    (a : ∀ {i j x}, Active L P r i j x → (U' (addr i j x) ↔ U (addr i j x)))
    (b : ∀ {i j y}, Active L P r i j y → (V' (addr i j y) ↔ V (addr i j y))) :
    Matches L P r R U' V' :=
  fun _ _ _ _ f t z => (a f).trans ((m _ _ _ _ f t z).trans (b t).symm)

theorem Active.fill (f : Active L P r i j x) (a : P.ok (T.action j (L.col i (num 0))) y) :
    Active L P r i j y := ⟨f.1,f.2.1,f.2.2.1,a⟩

private theorem mirror {z : M} (b : le r H)
    (f : Active L P r i j x) (g : Active L P r k q z)
    (w : Span P r y (image T j (L.col i)) z (image T q (L.col k))) :
    ∃ p, z = P.push p y ∧ Active L P r k q (P.push p x) ∧
      Reach L P r (addr i j x) (addr k q (P.push p x)) := by
  obtain ⟨p,hp,rfl,agree,edge⟩ := w
  have sm := lt_of_le_of_lt edge (g.front b).top
  have a := P.valid f.2.2.2 hp (((f.front b).map sm).bound (zero_le _))
  have le' : le (T.action p (image T j (L.col i) (num 0))) (image T q (L.col k) (num 0)) := by
    rcases zero_le r with pos|eq
    · exact .inr (agree _ pos)
    · rw [eq]
      exact edge
  have u := g.fill (P.extend a le' ((g.front b).bound (zero_le _)))
  exact ⟨p,rfl,u,i,j,x,k,q,_,rfl,rfl,f,u,p,hp,rfl,agree,edge⟩

theorem Matches.denied (m : Matches L P r R U V) (b : le r H) (p : Portable P R) :
    Matches L P r R (Denied L P r U) (Denied L P r V) := by
  intro i j x y f g a
  constructor
  · rintro no _ ⟨n,t,u,k,q,z,e,rfl,_,c,w⟩ yes
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj e
    obtain ⟨j,rfl,h,edge⟩ := mirror b f c w
    exact no _ edge ((m _ _ _ _ h c (p j _ _ a)).mpr yes)
  · rintro no _ ⟨n,t,u,k,q,z,e,rfl,_,c,w⟩ yes
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj e
    obtain ⟨j,rfl,h,edge⟩ := mirror b g c w
    exact no _ edge ((m _ _ _ _ c h (p j _ _ a)).mp yes)

#print axioms Matches.denied
end LTF.TOP3.Command
