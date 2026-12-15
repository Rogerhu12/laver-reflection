import LTF.CHOICE.ZMaps

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {i j k l h m n : T} {x y z u v s t : X}

theorem ordinalAt (a : Name w e k i x) :
    Real w e k (ordinal i) (G.Ordinal w.mem x) := by
  unfold ordinal G.Ordinal
  apply Real.both (transAt a)
  apply Real.both
  · apply allMembers a
    exact fun _ D => transAt D
  have c : Real w e k
      (onSet i fun p => onSet i fun q =>
        joinZ orS (memZ p q) (joinZ orS (eqZ p q) (memZ q p)))
      (∀ d, w.mem d x → ∀ f, w.mem f x → w.mem d f ∨ d = f ∨ w.mem f d) := by
    apply allMembers a
    intro d D
    apply allMembers (a.up d)
    intro f F
    exact (edgeAt (D.up f) F).alt ((equalAt (D.up f) F).alt (edgeAt F (D.up f)))
  refine c.convert ⟨?_,?_⟩
  · intro H d f hd hf
    rcases H d hd f hf with df|eq|fd
    · exact .inr (.inl df)
    · exact .inl eq
    · exact .inr (.inr fd)
  · intro H d hd f hf
    rcases H d f hd hf with eq|df|fd
    · exact .inr (.inl eq)
    · exact .inl df
    · exact .inr (.inr fd)

theorem limitAt (a : Name w e k i x) :
    Real w e k (limitZ i) (G.Limit w.mem x) := by
  unfold limitZ G.Limit
  apply Real.both (ordinalAt a)
  apply Real.both (empty a).neg
  apply allMembers a
  intro d D
  apply pickMember (a.up d)
  exact fun f F => edgeAt (D.up f) F

theorem stageIff {r : X → X → Prop} :
    H6.Rank.Stage r x y ↔ G.RankStage r x y := by
  constructor
  · rintro ⟨D,f,h,⟨rows,values⟩,p,t⟩
    refine ⟨D,f,h,rows,?_,p,t⟩
    intro i hi
    obtain ⟨b,e,u⟩ := values i hi
    exact ⟨b,e,fun c hc => (u c hc).symm⟩
  · rintro ⟨D,f,h,rows,values,p,t⟩
    refine ⟨D,f,h,⟨rows,?_⟩,p,t⟩
    intro i hi
    obtain ⟨b,e,u⟩ := values i hi
    exact ⟨b,e,fun c hc => (u c hc).symm⟩

theorem ruleAt (a : Name w e k i x) (b : Name w e k j y) (c : Name w e k l z) :
    Real w e k (allZ fun d => joinZ iffS (memZ d l)
      (inSet j fun q => exZ fun f => joinZ andS (atZ i q f) (subSet d f)))
      (H6.Rank.Rule w.mem x y z) := by
  unfold H6.Rank.Rule
  apply allNames
  intro d D
  apply Real.iff' (edgeAt D (c.up d))
  have t : Real w (w.put e (Source.closedCode k) d) (inc k) (inSet j fun q => exZ fun f =>
      joinZ andS (atZ i q f) (subSet k f))
      (∃ q, w.mem q y ∧ ∃ f, G.Reads w.mem x q f ∧ G.Sub w.mem d f) := by
    apply pickMember (b.up d)
    intro q Q
    apply pick
    intro f F
    exact (atEntry (((a.up d).up q).up f) (Q.up f) F).both
      (subsetAt ((D.up q).up f) F)
  refine t.convert ⟨?_,?_⟩
  · rintro ⟨q,hq,f,hf,p⟩
    exact ⟨q,f,hq,hf,p⟩
  · rintro ⟨q,f,hq,hf,p⟩
    exact ⟨q,hq,f,hf,p⟩

theorem levelAt (a : Name w e k i x) (b : Name w e k j y) :
    Real w e k (level i j) (G.RankStage w.mem x y) := by
  refine Real.convert (P := H6.Rank.Stage w.mem x y) ?_ stageIff
  unfold level ex₂ H6.Rank.Stage
  apply pick
  intro d D
  apply pick
  intro f F
  have A := (a.up d).up f
  apply Real.both (nextAt A (D.up f))
  apply Real.both (graph F (D.up f))
  apply Real.both (atEntry F A ((b.up d).up f))
  unfold all₂
  apply allNames
  intro q Q
  apply allNames
  intro t T'
  have g := (F.up q).up t
  exact (atEntry g (Q.up t) T').imp (ruleAt g (Q.up t) T')

#print axioms levelAt
end LTF.CHOICE.Scheme
