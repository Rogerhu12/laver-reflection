import LTF.CHOICE.CollapseIdentify
import LTF.CHOICE.CollapseTrimEval

/-! The left factor is included by the identity on the actual sets
of pairs. This identifies the evaluation of every cleaned name. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K L A B W δ ν : X}
  {P Q T : LTF.CHOICE.Poset r}

theorem Partition.literal (g : Partition r K A B) (S : Sets r)
    (reg : Regular r d) (o : WellOrdered r K W) (h : Presents r d K L P)
    (u : Presents r d A L Q) {f : Factors P Q T}
    (part : ∀ p : P.Cond, Piece r A p.val (f.left p).val) : Literal f := by
  intro q
  have m := (u.carrier _).mp q.property
  have lift : Condition r d K L q.val := by
    refine ⟨?_,m.one,m.enlarge S reg o g.left⟩
    intro z mz
    obtain ⟨x,y,mx,e,k⟩ := m.typed z mz
    exact ⟨x,y,g.left x mx,e,k⟩
  let p : P.Cond := ⟨q.val,(h.carrier _).mpr lift⟩
  refine ⟨p,rfl,?_⟩
  intro t
  rw [h.order,u.order]
  constructor
  · intro l z mz
    obtain ⟨x,y,mx,_,k⟩ := m.typed z mz
    exact (part t z).mpr ⟨l z mz,x,y,mx,k⟩
  exact fun l z mz => ((part t z).mp (l z mz)).1

theorem Product.literalFactor (big : Product r d ν K) (small : Product r d δ A)
    (S : Sets r) (reg : Regular r d) (ord : Ordinal r ν) (low : r δ ν)
    (h : Presents r d K L P) (u : Presents r d A L Q) :
    ∃ B T, Partition r K A B ∧ Presents r d B L T ∧ ∃ f : Factors P Q T, Literal f := by
  have sub : ∀ x, r x A → r x K := by
    intro x m
    obtain ⟨i,j,mi,mj,z⟩ := (small x).mp m
    exact (big x).mpr ⟨i,j,mi,ord.1 δ low j mj,z⟩
  obtain ⟨B,g⟩ := S.complement sub
  obtain ⟨T,v⟩ := S.poset d B L
  obtain ⟨W,w⟩ := big.ordered S reg.limit.1 ord
  obtain ⟨f,k⟩ := g.factorWith S reg w h u v
  exact ⟨B,T,g,v,f,g.literal S reg w h u k⟩

namespace Factors
variable {H : P.Cond → Prop} (f : Factors P Q T)
  (C : Q.Context (f.projection.project H)) (M : Base r) (E : P.Context H)

theorem literalRecovery (lit : Literal f) {Y : Type} {s : Y → Y → Prop} {a : Y}
    {inc : Y → C.Universe} (S : Sets s) (I : Initial s C.mem inc)
    (cut : ∀ t, Slice s (fun z => C.mem (inc z) t))
    (eq : inc a = C.check M d)
    (reg : Regular r d) (dc : BelowDC r d)
    (left : Presents r d A L Q) (right : Presents r d B L T) :
    ∃ i : C.Universe → E.Universe, Initial C.mem E.mem i ∧
      (∀ x, i (C.check M x) = E.check M x) ∧
      (∀ x, i (C.eval x) = E.eval (Trim.clean M Q.base x)) ∧
      Recovers s E.mem (fun x => i (inc x)) a := by
  obtain ⟨i,hi,li,recov,F,h,rfl⟩ := f.recoversWith C M E S I cut eq reg dc left right
  exact ⟨_,hi,li,Literal.value f C M E lit h,recov⟩

end Factors
#print axioms Product.literalFactor
#print axioms Factors.literalRecovery
end LTF.CHOICE.Collapse
