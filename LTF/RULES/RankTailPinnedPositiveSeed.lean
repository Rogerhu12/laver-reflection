import LTF.RULES.RankTailPinnedSources

/-! Fix a cofinal actual positive source in the literal seed before
response minima are selected. The original graph and history remain. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS newP newS k old l base rows goalCut columns q chosen
  keyCut limit graph a d point requested table : M}

theorem Family.forgetSeed
    (source : Family h r newP newS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table)
    (included : Free.Includes seedP seedS newP newS) :
    Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table := by
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩ := source
  have original : Free.Includes seedP seedS p s :=
    ⟨fun c e hit => keep.1 c e (included.1 c e hit),
      fun c e hit => keep.2 c e (included.2 c e hit)⟩
  exact ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,original,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩

theorem Occurs.forgetSeed
    (source : Occurs h r newP newS k old l base rows goalCut columns q chosen
      keyCut limit graph a d point requested)
    (included : Free.Includes seedP seedS newP newS) :
    Occurs h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d point requested := by
  obtain ⟨c,e,table,actual,p,s,u,v,equal,hit,large,above,goalRoom,windowRoom,box,
    mask,keep,left,right,joint,atoms,history,record,positive,negative,ready,safe⟩ := source
  have original : Free.Includes seedP seedS p s :=
    ⟨fun c e hit => keep.1 c e (included.1 c e hit),
      fun c e hit => keep.2 c e (included.2 c e hit)⟩
  exact ⟨c,e,table,actual,p,s,u,v,equal,hit,large,above,goalRoom,windowRoom,box,
    mask,original,left,right,joint,atoms,history,record,positive,negative,ready,safe⟩

theorem pinPositive {c e : M}
    (occurs : ∀ requested,
      Occurs h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d (pair c e) requested) :
    ∃ joined,
      (∀ other env, mark joined other env ↔
        mark seedP other env ∨ (other = c ∧ env = e)) ∧
      mark joined c e ∧ Free.Includes seedP seedS joined seedS ∧
      (∀ requested, ∃ table,
        Family h r joined seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d requested table) ∧
      Live h joined seedS ∧
      ExtendibleTables.Extendible
        (Family h r joined seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d) l base := by
  obtain ⟨one,single⟩ := Diagonal.singleton c e
  obtain ⟨joined,union⟩ := Join.combine seedP one
  have records (other env : M) :
      mark joined other env ↔ mark seedP other env ∨ (other = c ∧ env = e) :=
    (union other env).trans (or_congr Iff.rfl (single other env))
  have included : Free.Includes seedP seedS joined seedS :=
    ⟨fun other env hit => (records other env).mpr (.inl hit),fun _ _ hit => hit⟩
  have every : ∀ requested, ∃ table,
      Family h r joined seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table := by
    intro requested
    obtain ⟨other,env,table,actual,p,s,u,v,equal,hit,large,above,goalRoom,windowRoom,box,
      mask,keep,left,right,joint,atoms,history,record,positive,negative,ready,safe⟩ :=
      occurs requested
    have sameCode : c = other := (pair_inj equal).1
    have sameEnv : e = env := (pair_inj equal).2
    subst other env
    have sourceMark : mark p c e := left.forget hit
    have stronger : Free.Includes joined seedS p s := by
      constructor
      · intro other env marked
        rcases (records other env).mp marked with oldMark | ⟨rfl,rfl⟩
        · exact keep.1 other env oldMark
        · exact sourceMark
      · exact keep.2
    exact ⟨table,actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,stronger,
      left,right,joint,atoms,history,record,positive,negative,ready,safe⟩
  exact ⟨joined,records,(records c e).mpr (.inr ⟨rfl,rfl⟩),included,
    every,(cofinal every).live,stable every⟩

#print axioms Family.forgetSeed
#print axioms Occurs.forgetSeed
#print axioms pinPositive
end LTF.RULES.RankTail.FiniteRefutation.Pinned
