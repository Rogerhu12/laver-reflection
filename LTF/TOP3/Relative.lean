import LTF.TOPJOIN.ThroughDef
import LTF.TOP3.EnvRead

/-! A family on a fixed support specifies the available members after
each row of the trial. The row carries its dyadic observations through the support. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M} {T : Table s t}
  {P : Slots T h M} {A B : M → M → Prop}
  {U b u v a c d i j k q r x y z : M}

structure Local (P : Slots T h M) : Prop where
  congr : ∀ {u x j k}, P.ok u x → Row T h j → Row T h k → lt (T.action j u) s →
    Through T u j k → P.push j x = P.push k x

structure Family (P : Slots T h M) (U : M) (A : M → M → Prop) : Prop where
  defin : Definable₂ A
  small : ∀ {j x}, A j x → Row T h j ∧ lt (T.action j U) s ∧ P.ok (T.action j U) x
  congr : ∀ {j k x}, Row T h j → Row T h k →
    Through T U j k → A j x → A k x
  move : ∀ {j q k x}, Row T h q → Compose T q j k → lt (T.action k U) s →
    A j x → A k (P.push q x)

/-- The pointwise criterion on heights remains sufficient. -/
theorem Local.ofPointwise (f : ∀ {u x j k}, P.ok u x → Row T h j → Row T h k →
    lt (T.action j u) s → (∀ i, le i u → T.action j i = T.action k i) →
    P.push j x = P.push k x) : Local P :=
  ⟨fun a b c d e => f a b c d e.atCoord⟩

theorem Family.ofPointwise (defin : Definable₂ A)
    (small : ∀ {j x}, A j x → Row T h j ∧ lt (T.action j U) s ∧ P.ok (T.action j U) x)
    (congr : ∀ {j k x}, Row T h j → Row T h k →
      (∀ i, le i U → T.action j i = T.action k i) → A j x → A k x)
    (move : ∀ {j q k x}, Row T h q → Compose T q j k → lt (T.action k U) s →
      A j x → A k (P.push q x)) : Family P U A :=
  ⟨defin,small,fun w v e => congr w v e.atCoord,move⟩

theorem Family.inter (f : Family P U A) (g : Family P U B) :
    Family P U (fun j x => A j x ∧ B j x) where
  defin := dp_and f.defin g.defin
  small t := f.small t.1
  congr p q e t := ⟨f.congr p q e t.1,g.congr p q e t.2⟩
  move p q e t := ⟨f.move p q e t.1,g.move p q e t.2⟩

/-- Composition is checked on all columns of the same table. -/
def ChainRow (T : Table s t) (h j q k : M) :=
  Row T h j ∧ Row T h q ∧ Row T h k ∧ Compose T j q k

theorem chainRow (w : Row T h j) (e : Row T h q) (g : Compose T j q k) :
    ChainRow T h j q k := ⟨w,e,g.row w e,g⟩

theorem chainDef (T : Table s t) (h : M) :
    Definable₄ (fun j q k (_ : M) => ChainRow T h j q k) := by
  let F := fun (j q k : M) => ∀ i, ∃ a b,
    StarAt T q i a ∧ StarAt T j a b ∧ StarAt T k i b
  have eq : ChainRow T h = fun j q k => Row T h j ∧ Row T h q ∧ Row T h k ∧ F j q k := by
    funext j q k
    apply propext
    constructor
    · rintro ⟨p,r,m,e⟩
      exact ⟨p,r,m,fun i => ⟨_,_,⟨r.small,rfl⟩,⟨p.small,rfl⟩,m.small,e.law i⟩⟩
    rintro ⟨p,r,m,f⟩
    refine ⟨p,r,m,m.small,fun i => ?_⟩
    obtain ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,_,a⟩ := f i
    exact a
  rw [eq]
  unfold Definable₄ F
  repeat' first
    | apply dpStarAt
    | apply dpRow
    | apply dp_and
    | apply dp_all
    | apply dp_ex
    | apply dt_var

def shifted (T : Table s t) (h : M) (A : M → M → Prop) (q j x : M) :=
  ∃ k, ChainRow T h j q k ∧ A k x

theorem shiftedAt (f : Family P U A) (a : Row T h j) (w : Row T h q)
    (l : Compose T j q k) : shifted T h A q j x ↔ A k x := by
  constructor
  · rintro ⟨r,⟨_,_,p,e⟩,t⟩
    exact f.congr p (l.row a w) (Through.equal (fun i => (e.law i).trans (l.law i).symm) U) t
  exact fun t => ⟨k,chainRow a w l,t⟩

theorem shiftedDef (T : Table s t) (h : M) (d : Definable₂ A) (q : M) :
    Definable₂ (shifted T h A q) := by
  unfold Definable₂ shifted
  apply dp_ex
  exact dp_and
    (app₄ (R := fun j q k (_ : M) => ChainRow T h j q k) (chainDef T h)
      (dt_var 1) (dt_const q) (dt_var 0) (dt_var 0))
    (app₂ d (dt_var 0) (dt_var 2))

#print axioms shiftedAt
end LTF.TOP3.Command.Relative
