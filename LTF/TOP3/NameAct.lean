import LTF.TOP3.NameTotal
import LTF.TOP3.OrbitPoints

/-! T3-R. A genuine row of a checked trial gives a partial embedding
of the ordinal and finite-set names. Membership is reflected even
when new ordinal blocks occur between the images. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}
variable {R U V : M → M → Prop}

open LTF.E.Coded.PAQuery (Act Table dpAct)
variable [IsPA M] {T : Table s t}

theorem moveEq (f : Faithful R) (p : Move R x a) (q : Move R y b) :
    x = y ↔ a = b := by
  constructor
  · intro e
    subst y
    exact single f.defin f.single _ _ _ p q
  intro e
  subst b
  exact reflection f.defin f.back p q

private theorem notBag (a i k : M) : ¬ mem (bag a) (ord i k) := by
  intro h
  obtain ⟨_,_,e,_⟩ := mem_ord.mp h
  exact bag_ne_ord e

theorem moveMem (f : Faithful R)
    (order : ∀ i j k l, R i j → R k l → (lt i k ↔ lt j l))
    (p : Move R x a) (q : Move R y b) : mem x y ↔ mem a b := by
  rcases q.view with ⟨i,j,n,rfl,rfl,e⟩|⟨v,w,rfl,rfl,_,_,g⟩
  · rcases p.view with ⟨k,l,m,rfl,rfl,t⟩|⟨v,w,rfl,rfl,_⟩
    · have eq : k = i ↔ l = j := by
        constructor
        · intro h
          subst k
          exact f.single _ _ _ t e
        intro h
        subst l
        exact f.back _ _ _ t e
      rw [H6.Names.comparable,H6.Names.comparable,before,before,order _ _ _ _ t e,eq]
    · exact iff_of_false (notBag _ _ _) (notBag _ _ _)
  · rw [mem_bag,mem_bag]
    exact g.real f.defin f.single f.back p

omit [IsPA M] in
theorem defAct (s t j : M) : Definable₂ (Act s t j) :=
  dpAct (dt_const j) (dt_var 0) (dt_var 1)

theorem actOrder (T : Table s t) (r : lt j (pow (num 2) s)) :
    ∀ i k a b, Act s t j i k → Act s t j a b → (lt i a ↔ lt k b) := by
  intro i k a b p q
  obtain ⟨_,g,rfl⟩ := (T.graph r i k).mp p
  obtain ⟨_,_,rfl⟩ := (T.graph r a b).mp q
  refine ⟨T.act_strict g,?_⟩
  intro h
  apply Classical.byContradiction
  exact fun n => not_lt_of_le (T.act_mono (le_of_not_lt n)) h

theorem faithful (l : lt (num 0) h) (hs : lt (num 0) s) (r : Row T h j) :
    Faithful (Act s t j) := by
  refine ⟨defAct ..,?_,?_,(T.graph r.small _ _).mpr ⟨hs,hs,r.fix _ l⟩⟩
  · intro a b c p q
    exact ((T.graph r.small _ _).mp p).2.2.symm.trans ((T.graph r.small _ _).mp q).2.2
  intro a b c p q
  rcases lt_trichotomy b c with z|z|z
  · exact (lt_irrefl _ ((actOrder T r.small _ _ _ _ p q).mp z)).elim
  · exact z
  · exact (lt_irrefl _ ((actOrder T r.small _ _ _ _ q p).mp z)).elim

theorem actComp {p q : M} (p₀ : Row T h p) (q₀ : Row T h q) (g : Compose T p q j) :
    ∀ a b c, Act s t q a b → Act s t p b c → Act s t j a c := by
  intro a b c e f
  obtain ⟨u,_,rfl⟩ := (T.graph q₀.small a b).mp e
  obtain ⟨_,v,rfl⟩ := (T.graph p₀.small _ c).mp f
  exact (T.graph g.small _ _).mpr ⟨u,v,g.action _⟩

#print axioms moveMem
#print axioms faithful
#print axioms actComp
end LTF.TOP3.Command.Names
