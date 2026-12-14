import LTF.TOP3.Compare

/-!
# Uniqueness on one domain

The two tables are on the same language and domain. The induction
predicate compares their entries at the *same* assignment, including
after a change of bound coordinate. It needs no transport hypothesis.
-/
namespace LTF.TOP3

open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
open LTF.TOP2 (Language FullTable)
variable {α : Type} {r : α → α → Prop} {n F V S T : α}

def Common (r : α → α → Prop) (S T a : α) :=
  ∀ s, Entry r S a s ↔ Entry r T a s

def CommonRow (r : α → α → Prop) (F S T : α) :=
  G.Row r (fun a => r a F ∧ Common r S T a)

private theorem byDomain {a : α}
    (src : FullTable r n V F S) (dst : FullTable r n V F T)
    (step : ∀ s, Maps r s n V → (Entry r S a s ↔ Entry r T a s)) :
    Common r S T a := by
  intro s
  exact ⟨fun e => (step s (src.typed e).2).mp e,fun e => (step s (dst.typed e).2).mpr e⟩

theorem commonEntries (lang : Language r n F)
    (src : FullTable r n V F S) (dst : FullTable r n V F T)
    (cut : CommonRow r F S T) :
    ∀ a, r a F → Common r S T a := by
  refine lang.induct (P := Common r S T) cut ?_ ?_ ?_ ?_
  · intro i j p hi hj code
    apply byDomain src dst
    intro s hs
    rcases code with eq | mem
    · exact ((src.2 s hs).1 i j p ⟨hi,hj,eq⟩).trans
        ((dst.2 s hs).1 i j p ⟨hi,hj,eq⟩).symm
    · exact ((src.2 s hs).2.1 i j p ⟨hi,hj,mem⟩).trans
        ((dst.2 s hs).2.1 i j p ⟨hi,hj,mem⟩).symm
  · intro a p ha ih code
    apply byDomain src dst
    intro s hs
    exact ((src.2 s hs).2.2.1 a p ⟨ha,code⟩).trans
      ((not_congr (ih s)).trans ((dst.2 s hs).2.2.1 a p ⟨ha,code⟩).symm)
  · intro a b p ha hb ia ib code
    apply byDomain src dst
    intro s hs
    refine ((src.2 s hs).2.2.2.1 a b p ⟨ha,hb,code⟩).trans
      (Iff.trans ?_ ((dst.2 s hs).2.2.2.1 a b p ⟨ha,hb,code⟩).symm)
    exact ⟨fun f h => (ib s).mp (f ((ia s).mpr h)),fun f h => (ib s).mpr (f ((ia s).mp h))⟩
  · intro i a p hi ha ih code
    apply byDomain src dst
    intro s hs
    refine ((src.2 s hs).2.2.2.2 i a p ⟨hi,ha,code⟩).trans
      (Iff.trans ?_ ((dst.2 s hs).2.2.2.2 i a p ⟨hi,ha,code⟩).symm)
    exact ⟨fun f t ht => (ih t).mp (f t ht),fun f t ht => (ih t).mpr (f t ht)⟩

private theorem members (ext : TOP2.Update.SetExt r)
    (src : FullTable r n V F S) (same : ∀ a, r a F → Common r S T a) :
    ∀ p, r p S → r p T := by
  intro p hp
  obtain ⟨a,s,ha,_,pair⟩ := src.1 p hp
  obtain ⟨q,hq,other⟩ := (same a ha s).mp ⟨p,hp,pair⟩
  exact (TOP2.Update.pair_unique ext other pair) ▸ hq

theorem tableUnique (ext : TOP2.Update.SetExt r) (lang : Language r n F)
    (src : FullTable r n V F S) (dst : FullTable r n V F T)
    (cut : CommonRow r F S T) : S = T := by
  have same := commonEntries lang src dst cut
  exact ext (fun p => ⟨members ext src same p,
    members (T := S) ext dst (fun a ha s => (same a ha s).symm) p⟩)

#print axioms commonEntries
#print axioms tableUnique
end LTF.TOP3
