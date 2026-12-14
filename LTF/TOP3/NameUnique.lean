import LTF.TOP3.NameCompose

/-! T3-R. Single-valuedness and injectivity of the induced relation
on names. The induction is on the source code, independently of
the size of the target or of either certificate. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}
variable {R U V : M → M → Prop}

variable [IsPA M]

theorem child (f : bit a x) : lt x (bag a) :=
  lt_trans (bit_lt f) (lt_of_le_of_lt (le_mul_of_pos_left zero_lt_two a)
    (lt_trans (lt_succ_self _) (fst_lt_pair _ _)))

def Single (R : M → M → Prop) := ∀ i j k, R i j → R i k → j = k

omit [IsPA M] in
theorem flipDef (d : Definable₂ R) : Definable₂ (fun j i => R i j) :=
  app₂ d (dt_var 1) (dt_var 0)

private theorem bagEq (na : normal b) (nb : normal c) (p : Matches U a b)
    (q : Matches U a c) (f : ∀ x, bit a x → ∀ y z, U x y → U x z → y = z) : b = c := by
  apply H6.Names.bag_ext na nb
  intro y
  rw [mem_bag,mem_bag]
  constructor
  · intro e
    obtain ⟨x,h,g⟩ := p.2 y e
    obtain ⟨z,r,k⟩ := q.1 x h
    rw [f x h y z g k]
    exact r
  · intro e
    obtain ⟨x,h,g⟩ := q.2 y e
    obtain ⟨z,r,k⟩ := p.1 x h
    rw [f x h y z g k]
    exact r

theorem single (d : Definable₂ R) (f : Single R) : Single (Move R) := by
  let P := fun x => ∀ y z, Move R x y → Move R x z → y = z
  have dm := moveDef d
  have dp : Definable P := by
    unfold P
    definable
  intro x
  apply strong_induction_on x dp
  intro u ih y z a b
  rcases a.view with ⟨i,j,k,rfl,rfl,r⟩|⟨l,m,rfl,rfl,_,n,p⟩
  · obtain ⟨v,rfl,t⟩ := b.atOrd
    rw [f _ _ _ r t]
  · obtain ⟨v,rfl,_,w,q⟩ := b.atBag
    rw [bagEq n w p q (fun x h => ih x (child h))]

theorem reflection (d : Definable₂ R) (f : Single (fun j i => R i j))
    (p : Move R x z) (q : Move R y z) : x = y :=
  single (flipDef d) f z x y p.flip q.flip

theorem Matches.real (m : Matches (Move R) a b) (d : Definable₂ R)
    (f : Single R) (g : Single (fun j i => R i j)) (e : Move R x y) :
    bit a x ↔ bit b y := by
  constructor
  · intro h
    obtain ⟨w,r,t⟩ := m.1 _ h
    rw [single d f _ _ _ e t]
    exact r
  · intro h
    obtain ⟨w,r,t⟩ := m.2 _ h
    rw [reflection d g e t]
    exact r

#print axioms single
#print axioms reflection
end LTF.TOP3.Command.Names
