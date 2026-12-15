import LTF.CHOICE.CollapseGlue

/-! The restriction maps are graphs in the ground model.  Reading
a graph outside the model uses only its uniquely specified values. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K L A B W : X}
  {P Q T : LTF.CHOICE.Poset r}

def GroundMap (P Q : LTF.CHOICE.Poset r) (down : P.Cond → Q.Cond) :=
  ∃ f, MapsTo r f P.base Q.base ∧
    ∀ p : P.Cond, ∀ x, Reads r f p.val x ↔ (down p).val = x

theorem Presents.split (h : Presents r d K L P) (S : Sets r)
    (u : Presents r d A L Q) (sub : ∀ x, r x A → r x K) :
    ∃ down : P.Cond → Q.Cond, GroundMap P Q down ∧
      ∀ p : P.Cond, Piece r A p.val (down p).val := by
  have total : ∀ t, r t P.base → ∃ q, r q Q.base ∧ Piece r A t q := by
    intro t m
    obtain ⟨q,b,k⟩ := ((h.carrier t).mp m).piece S sub
    exact ⟨q,(u.carrier q).mpr b,k⟩
  obtain ⟨f,m,e⟩ := S.collect (pieceFormula r A) total
    (fun _ _ _ _ _ _ a b => a.unique S b)
  let val := fun p : P.Cond => Classical.choose (m.2.1 p.val p.property)
  have read (p : P.Cond) : Reads r f p.val (val p) :=
    (Classical.choose_spec (m.2.1 p.val p.property)).1
  let down := fun p : P.Cond => (⟨val p,m.2.2 _ _ (read p)⟩ : Q.Cond)
  refine ⟨down,⟨f,m,?_⟩,fun p => ((e _ _).mp (read p)).2.2⟩
  intro p x
  exact ⟨fun q => LTF.CHOICE.Collapse.single m (read p) q,fun eq => eq ▸ (show Reads r f p.val (down p).val from read p)⟩

theorem Partition.order (g : Partition r K A B) (h : Presents r d K L P)
    (u : Presents r d A L Q) (v : Presents r d B L T)
    {l : P.Cond → Q.Cond} {k : P.Cond → T.Cond}
    (left : ∀ p : P.Cond, Piece r A p.val (l p).val)
    (right : ∀ p : P.Cond, Piece r B p.val (k p).val)
    (p q : P.Cond) :
    P.order.le p q ↔ Q.order.le (l p) (l q) ∧ T.order.le (k p) (k q) := by
  apply (h.order p q).trans
  constructor
  · intro sub
    exact ⟨(u.order _ _).mpr ((left q).mono (left p) sub),
      (v.order _ _).mpr ((right q).mono (right p) sub)⟩
  rintro ⟨e,f⟩ z m
  have glued (t : P.Cond) := g.rebuild ((h.carrier _).mp t.property) (left t) (right t)
  exact (glued p z).mpr (((glued q z).mp m).imp ((u.order _ _).mp e z) ((v.order _ _).mp f z))

theorem Partition.merge (g : Partition r K A B) (S : Sets r)
    (reg : Regular r d) (o : WellOrdered r K W) (h : Presents r d K L P)
    (u : Presents r d A L Q) (v : Presents r d B L T)
    (q : Q.Cond) (t : T.Cond) :
    ∃ p : P.Cond, Piece r A p.val q.val ∧ Piece r B p.val t.val ∧
      ∀ w : P.Cond, Piece r A w.val q.val → Piece r B w.val t.val → w = p := by
  obtain ⟨p,m,l,k⟩ := g.glue S reg o ((u.carrier _).mp q.property) ((v.carrier _).mp t.property)
  refine ⟨⟨p,(h.carrier p).mpr m⟩,l,k,?_⟩
  intro w a b
  have e := g.rebuild ((h.carrier _).mp w.property) a b
  exact Subtype.ext (S.ext w.val p (fun z => (e z).trans (g.rebuild m l k z).symm))

#print axioms Presents.split
#print axioms Partition.merge
end LTF.CHOICE.Collapse
