import LTF.TOP1.HistoryRule

/-! T1-R: PA-definability of actual stage/history incidence.
The packed parameters are only arithmetic inputs to formulas;
the objects read by PairData are genuine Kuratowski set rows. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

theorem rowShapeDef : Definable (RowShape (M := M)) := by
  unfold RowShape stageTag Names.ord Names.bag Names.boundary pair S
  definable

private theorem stageOfAux (S T : M → Prop) (E C : M → M → Prop)
    (hs : Definable S) (ht : Definable T)
    (he : Definable₂ E) (hc : Definable₂ C) :
    Definable₂ (fun i y => S y ∧ T y ∧ ∀ x, E x y ↔ C i x) := by
  definable

theorem stageOfDef : Definable₂ (StageOf (M := M)) :=
  stageOfAux _ _ _ _ rowShapeDef typedDef stageMemberDef cutBinary

def DoubleData (d p : M) :=
  ∃ a b, d = pair a b ∧ DoubleRow a b p

private theorem doubleAux (R : M → Prop) (E : M → M → Prop)
    (hr : Definable R) (he : Definable₂ E) :
    Definable₂ (fun d p => ∃ a b, d = pair a b ∧
      (R p ∧ ∀ x, E x p ↔ x = a ∨ x = b)) := by
  unfold pair S
  definable

theorem doubleDataDef : Definable₂ (DoubleData (M := M)) :=
  doubleAux _ _ rowShapeDef stageMemberDef

theorem doubleDataAt {a b p : M} :
    DoubleData (pair a b) p ↔ DoubleRow a b p := by
  constructor
  · rintro ⟨c,d,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact h
  · exact fun h => ⟨a,b,rfl,h⟩

def PairData (d p : M) :=
  ∃ a b, d = pair a b ∧ PairRow a b p

private theorem pairAux (D : M → M → Prop) (hd : Definable₂ D) :
    Definable₂ (fun d p => ∃ a b, d = pair a b ∧ ∃ u v,
      D (pair a a) u ∧ D (pair a b) v ∧ D (pair u v) p) := by
  unfold pair S
  definable

theorem pairDataDef : Definable₂ (PairData (M := M)) := by
  have eq : PairData (M := M) = (fun d p => ∃ a b, d = pair a b ∧
      ∃ u v, DoubleData (pair a a) u ∧ DoubleData (pair a b) v ∧
        DoubleData (pair u v) p) := by
    funext d p
    apply propext
    simp only [PairData,PairRow,doubleDataAt]
  rw [eq]
  exact pairAux _ doubleDataDef

theorem pairDataAt {a b p : M} :
    PairData (pair a b) p ↔ PairRow a b p := by
  constructor
  · rintro ⟨c,d,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact h
  · exact fun h => ⟨a,b,rfl,h⟩

def EntryData (e p : M) :=
  ∃ a y, mem a e ∧ StageOf a y ∧ Typed p ∧ PairData (pair a y) p

private theorem entryAux (E A P : M → M → Prop) (D : M → Prop)
    (he : Definable₂ E) (ha : Definable₂ A)
    (hp : Definable₂ P) (hd : Definable D) :
    Definable₂ (fun e p => ∃ a y, E a e ∧ A a y ∧
      D p ∧ P (pair a y) p) := by
  unfold pair S
  definable

theorem entryDataDef : Definable₂ (EntryData (M := M)) :=
  entryAux _ _ _ _ FiniteGraph.memDef stageOfDef pairDataDef typedDef

theorem entryDataAt {i k p : M} :
    EntryData (ord i (S k)) p ↔ HistoryMember i k p := by
  constructor
  · rintro ⟨a,y,h,hy,tp,hp⟩
    obtain ⟨u,v,rfl,_⟩ := Names.mem_ord.mp h
    exact ⟨u,v,y,h,hy,tp,pairDataAt.mp hp⟩
  · rintro ⟨a,b,y,h,hy,tp,hp⟩
    exact ⟨ord a b,y,h,hy,tp,pairDataAt.mpr hp⟩

private theorem historyAux (E P : M → M → Prop)
    (he : Definable₂ E) (hp : Definable₂ P) :
    Definable₂ (fun x y => E x y ∨ ∃ i k,
      lt (num 0) i ∧ y = historyTag i k ∧ P (ord i (S k)) x) := by
  unfold historyTag Names.graph Names.ord pair S
  definable

theorem historyRelDef : Definable₂ (HistoryRel (M := M)) := by
  have eq : HistoryRel (M := M) = (fun x y => StageMember x y ∨
    ∃ i k, lt (num 0) i ∧ y = historyTag i k ∧ EntryData (ord i (S k)) x) := by
    funext x y
    apply propext
    simp only [HistoryRel,entryDataAt]
  rw [eq]
  exact historyAux _ _ stageMemberDef entryDataDef

#print axioms stageOfDef
#print axioms pairDataDef
#print axioms historyRelDef
end LTF.TOP1.RankNames
