import LTF.CHOICE.Scope
import LTF.CHOICE.TapeStages

namespace LTF.CHOICE.Base
open G Poset
variable {X : Type} {r : X → X → Prop} (B : Base r)
variable {a b c i j x y z u v t V W f g : X}

theorem rankOrd (x : X) : Ordinal r (B.rank x) := by
  let P := fun x => ∀ y, B.rank x = y → Ordinal r y
  have d : TypedPure r id P := by
    unfold P
    apply TypedPure.all
    exact .imp (B.rankDef (.wk .root) .top) (ordinalPure .top)
  suffices P x from this _ rfl
  apply B.induct d
  rintro a prev y rfl
  have one {u : X} (m : r u (B.rank a)) : Ordinal r u := by
    obtain ⟨i,h,k⟩ := (B.rankFormula a u).mp m
    have ord := prev i h _ rfl
    rcases k with low|rfl
    · exact ord.down low
    exact ord
  refine ⟨?_,fun _ m => (one m).1,fun _ _ m h => B.compareOrd (one m) (one h)⟩
  intro u m v h
  obtain ⟨i,k,l⟩ := (B.rankFormula a u).mp m
  apply (B.rankFormula a v).mpr
  refine ⟨i,k,.inl ?_⟩
  rcases l with e|rfl
  · exact (prev i k _ rfl).1 _ e _ h
  exact h

theorem rankBound (h : Ordinal r a) (x : X) :
    Sub r (B.rank x) a ↔ ∀ i, r i x → r (B.rank i) a := by
  constructor
  · exact fun d i k => d _ (B.rankMem k)
  intro f z m
  obtain ⟨i,e,k⟩ := (B.rankFormula x z).mp m
  rcases k with g|rfl
  · exact h.1 _ (f i e) _ g
  exact f i e

theorem memStage (h : Ordinal r a) (x : X) :
    r x (B.stage a) ↔ r (B.rank x) a := by
  let P := fun t => ∀ b u v, Ordinal r b → B.rank t = u → B.stage b = v → (r t v ↔ r u b)
  have d : TypedPure r id P := by
    unfold P
    apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.imp (ordinalPure (.wk (.wk .top)))
    apply TypedPure.imp (B.rankDef (.wk (.wk (.wk .root))) (.wk .top))
    apply TypedPure.imp (B.stageDef (.wk (.wk .top)) .top)
    exact .iff' (.mem (.wk (.wk (.wk .root))) .top) (.mem (.wk .top) (.wk (.wk .top)))
  suffices P x from this a _ _ h rfl rfl
  apply B.induct d
  rintro t prev b u v ord rfl rfl
  rw [B.stageFormula]
  constructor
  · rintro ⟨i,m,s⟩
    have k := ord.down m
    have e : Sub r (B.rank t) i :=
      (B.rankBound k t).mpr (fun z j => (prev z j i _ _ k rfl rfl).mp (s z j))
    rcases B.ordLe (B.rankOrd t) k e with q|q
    · exact q.symm ▸ m
    exact ord.1 i m _ q
  intro m
  have k := B.rankOrd t
  exact ⟨B.rank t,m,fun z j => (prev z j _ _ _ k rfl rfl).mpr (B.rankMem j)⟩

theorem rankSub (h : Ordinal r a) (x : X) :
    Sub r x (B.stage a) ↔ Sub r (B.rank x) a :=
  ⟨fun f => (B.rankBound h x).mpr (fun i m => (B.memStage h i).mp (f i m)),
    fun g i m => (B.memStage h i).mpr (g _ (B.rankMem m))⟩

theorem height (h : Ordinal r a) : B.rank (B.stage a) = a := by
  have sub : Sub r (B.rank (B.stage a)) a :=
    (B.rankSub h _).mp (fun _ m => m)
  rcases B.ordLe (B.rankOrd _) h sub with e|e
  · exact e
  exact (B.ir _ ((B.memStage h _).mpr e)).elim

theorem rankOrdinal (h : Ordinal r a) : B.rank a = a := by
  let P := fun x => Ordinal r x → B.rank x = x
  have d : TypedPure r id P := .imp (ordinalPure .root) (B.rankDef .root .root)
  suffices P a from this h
  apply B.induct d
  intro x prev ord
  apply B.ext
  intro z
  constructor
  · intro m
    obtain ⟨i,k,e⟩ := (B.rankFormula x z).mp m
    rw [prev i k (ord.down k)] at e
    exact e.elim (fun g => ord.1 i k z g) (fun g => g.symm ▸ k)
  intro m
  exact (B.rankFormula x z).mpr ⟨z,m,.inr (prev z m (ord.down m)).symm⟩

theorem rankLaws {ω : X} (ord : Ordinal r ω) :
    RankLaws r ω B.rank B.stage B.succ where
  ext := B.ext
  ir := B.ir
  ordOmega := ord
  ordRank := B.rankOrd
  ordSucc _ := B.succOrd
  step := B.step
  cmp _ _ := B.compareOrd
  rankStage _ := B.stageAt
  height _ := B.height
  mem _ := B.memStage

#print axioms rankOrd
#print axioms memStage
#print axioms rankLaws
end LTF.CHOICE.Base
