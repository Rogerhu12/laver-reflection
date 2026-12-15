import LTF.CHOICE.CollapseSplit
import LTF.CHOICE.LiftProjection

/-! Exact factorization and prefix replacement for a column cut.
The second forcing still has the same closure bound as the first. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K L A B W δ ν : X}
  {P Q T : LTF.CHOICE.Poset r}

structure Factors (P Q T : LTF.CHOICE.Poset r) where
  left : P.Cond → Q.Cond
  right : P.Cond → T.Cond
  combine : Q.Cond → T.Cond → P.Cond
  leftGraph : GroundMap P Q left
  rightGraph : GroundMap P T right
  first : ∀ q t, left (combine q t) = q
  second : ∀ q t, right (combine q t) = t
  together : ∀ p, combine (left p) (right p) = p
  order : ∀ p q, P.order.le p q ↔
    Q.order.le (left p) (left q) ∧ T.order.le (right p) (right q)

def Factors.projection (f : Factors P Q T) : Lift.Projection Q.order P.order where
  down := f.left
  splice p s := f.combine s (f.right p)
  mono := fun {p q} h => ((f.order p q).mp h).1
  cut := fun {_ _} _ => f.first _ _
  strengthen := by
    intro p s e
    apply (f.order _ _).mpr
    rw [f.first,f.second]
    exact ⟨e,T.order.refl _⟩
  glb := by
    intro p t s _ e k
    apply (f.order _ _).mpr
    rw [f.first,f.second]
    exact ⟨k,((f.order t p).mp e).2⟩

theorem Partition.factorWith (g : Partition r K A B) (S : Sets r)
    (reg : Regular r d) (o : WellOrdered r K W) (h : Presents r d K L P)
    (u : Presents r d A L Q) (v : Presents r d B L T) :
    ∃ f : Factors P Q T, ∀ p : P.Cond, Piece r A p.val (f.left p).val := by
  obtain ⟨l,gl,a⟩ := h.split S u g.left
  obtain ⟨k,gk,b⟩ := h.split S v g.right
  let join := fun q t => Classical.choose (g.merge S reg o h u v q t)
  have pair (q : Q.Cond) (t : T.Cond) :
      Piece r A (join q t).val q.val ∧ Piece r B (join q t).val t.val ∧
      ∀ w : P.Cond, Piece r A w.val q.val → Piece r B w.val t.val → w = join q t :=
    Classical.choose_spec (g.merge S reg o h u v q t)
  refine ⟨⟨l,k,join,gl,gk,?_,?_,?_,g.order h u v (l := l) (k := k) a b⟩,a⟩
  · exact fun q t => Subtype.ext ((a _).unique S (pair q t).1)
  · exact fun q t => Subtype.ext ((b _).unique S (pair q t).2.1)
  exact fun p => ((pair _ _).2.2 p (a p) (b p)).symm

theorem Partition.factor (g : Partition r K A B) (S : Sets r)
    (reg : Regular r d) (o : WellOrdered r K W) (h : Presents r d K L P)
    (u : Presents r d A L Q) (v : Presents r d B L T) : Nonempty (Factors P Q T) := by
  obtain ⟨f,_⟩ := g.factorWith S reg o h u v
  exact ⟨f⟩

theorem Product.factor (big : Product r d ν K) (small : Product r d δ A)
    (S : Sets r) (reg : Regular r d) (ord : Ordinal r ν) (low : r δ ν)
    (h : Presents r d K L P) (u : Presents r d A L Q) :
    ∃ B T, Partition r K A B ∧ Presents r d B L T ∧ Nonempty (Factors P Q T) := by
  have sub : ∀ x, r x A → r x K := by
    intro x m
    obtain ⟨i,j,mi,mj,o⟩ := (small x).mp m
    exact (big x).mpr ⟨i,j,mi,ord.1 δ low j mj,o⟩
  obtain ⟨B,g⟩ := S.complement sub
  obtain ⟨T,v⟩ := S.poset d B L
  obtain ⟨W,w⟩ := big.ordered S reg.limit.1 ord
  exact ⟨B,T,g,v,g.factor S reg w h u v⟩

#print axioms Product.factor
end LTF.CHOICE.Collapse
