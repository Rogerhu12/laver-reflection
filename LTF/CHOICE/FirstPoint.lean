import LTF.CHOICE.ShiftOmega

namespace LTF.CHOICE.RankEmbedding
open G TOP3.Separator A.Model
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
  {D : TapeModel.Data M X r} {l t V W f : X} {E : RankEmbedding D l t V W f}

structure First (E : RankEmbedding D l t V W f) (a : Obj r V) : Prop where
  below : r a.val l
  ord : Ordinal r a.val
  moved : ¬ Reads r f a.val a.val
  fixed : ∀ x, r x a.val → Reads r f x x

namespace First
variable {a : Obj r V} (d : E.First a)
include d

theorem above : r a.val (E.move a).val := by
  have sub : Sub r a.val (E.move a).val := by
    intro x k
    let u : Obj r V := ⟨x,E.source.closed _ a.property _ k⟩
    have h : r (E.move u).val (E.move a).val := (E.map.edge u a).mp k
    rwa [(E.read u).mp (d.fixed _ k)] at h
  rcases D.base.ordLe d.ord (E.ordinal a d.ord) sub with eq|m
  · exact (d.moved ((E.read a).mpr eq.symm)).elim
  exact m

theorem limit : Limit r a.val := by
  let b : Obj r W := ⟨a.val,E.target.closed _ (E.move a).property _ d.above⟩
  refine ⟨d.ord,?_,?_⟩
  · intro h
    obtain ⟨u,k⟩ := E.map.tv (fun z => Inside r W z (E.move a))
      (.mem .root (.param a)) ⟨b,d.above⟩
    exact h u.val ((E.map.edge u a).mpr k)
  intro x k
  let u : Obj r V := ⟨x,E.source.closed _ a.property _ k⟩
  have ub : Inside r W (E.move u) b := by
    change r (E.move u).val a.val
    rwa [(E.read u).mp (d.fixed x k)]
  obtain ⟨z,m,n⟩ := E.map.tv
    (fun y => Inside r W y (E.move a) ∧ Inside r W (E.move u) y)
    (.both (.mem .root (.param a)) (.mem (.param u) .root)) ⟨b,d.above,ub⟩
  exact ⟨z.val,(E.map.edge z a).mpr m,(E.map.edge u z).mpr n⟩

theorem beyond : ¬ Sub r a.val D.omega := by
  intro h
  have n := (D.isNumber _).mp (E.mapsNatural a h _ d.above)
  rcases Arithmetic.peel D.base D.inductiveOmega n with e|⟨x,k,t⟩
  · exact d.limit.2.1 e
  obtain ⟨y,m,l⟩ := d.limit.2.2 x k
  rcases (t y).mp m with v|e
  · exact D.base.asymm l v
  · exact D.base.ir x (e ▸ l)

theorem large : r D.omega a.val := by
  have no : ∃ x, r x a.val ∧ ¬ r x D.omega := by
    apply Classical.byContradiction
    intro h
    exact d.beyond (fun x m => Classical.byContradiction (fun v => h ⟨x,m,v⟩))
  obtain ⟨z,hz,out,low⟩ := D.base.toSets.least
    (P := fun x => ¬ r x D.omega) (.neg (.mem .root (.param D.omega))) d.ord.1 no
  have ord := d.ord.down hz
  have ind : InductiveSet r z := by
    obtain ⟨e,empty⟩ := D.empty
    have le := D.base.ordLe (a := e) (b := z)
      ⟨fun x m => (empty x m).elim,fun x m => (empty x m).elim,
        fun x _ m => (empty x m).elim⟩ ord (fun x m => (empty x m).elim)
    have eZ : r e z := le.resolve_left (fun eq => out
      (eq ▸ (D.isNumber e).mpr (Arithmetic.zero D.base empty)))
    refine ⟨⟨e,eZ,empty⟩,?_⟩
    intro x m
    have sub : Sub r (D.base.succ x) z := by
      intro y k
      rcases (D.base.next x y).mp k with h|rfl
      · exact ord.1 _ m _ h
      exact m
    have small := D.base.ordLe (D.base.succOrd (ord.down m)) ord sub
    have nat := (D.isNumber x).mp (Classical.byContradiction (low x m))
    have ne : D.base.succ x ≠ z := fun eq => out
      (eq ▸ (D.isNumber _).mpr (Arithmetic.succ D.base nat (D.base.next x)))
    exact ⟨_,small.resolve_left ne,D.base.next x⟩
  have eq := D.base.ext z D.omega fun x =>
    ⟨fun m => Classical.byContradiction (low x m),fun m => (D.isNumber x).mp m z ind⟩
  exact eq ▸ hz

#print axioms large
end First
end LTF.CHOICE.RankEmbedding
