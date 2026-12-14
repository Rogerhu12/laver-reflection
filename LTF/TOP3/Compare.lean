import LTF.TOP3.Exchange
import LTF.TOP2.LanguageRows
import LTF.TOP2.Update

/-!
# Agreement on one pair of complete truth tables

The induction predicate is a statement about every transported pair.
The row hypothesis is one separation instance on the given internal
language. Only the target table is used in the counterexample test.
-/
namespace LTF.TOP3
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Atomic (Transport EachTuple Single single Node Agree)
open LTF.TOP2 (Language FullTable)

variable {α : Type} {r : α → α → Prop} {e n V W F S T : α}

/-- The assignment operation used in the binder step follows from one
separation removing a specified pair from an old assignment. -/
theorem changesOfRows (ext : TOP2.Update.SetExt r) (d : G.Rows r)
    (cut : ∀ s, Maps r s n V → ∀ z, G.Row r (fun w => r w s ∧ w ≠ z)) :
    Changes r n V :=
  fun s hs i hi x hx => TOP2.Update.construct ext hs hi hx (d.op i x)
    (TOP2.Update.exchange_of_rows d (cut s hs))

section Internal
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {h : M}

theorem internalChanges {n V : H6.Obj h} (hn : B.ArithGraph.InOmega H6.rel n) :
    Changes H6.rel n V :=
  fun _ hs _ hi _ hx => TOP2.Update.internal hn hs hi hx

end Internal

def ComparisonRow (r : α → α → Prop) (e n V W F S T : α) :=
  G.Row r (fun p => r p F ∧ Compare r e n V W S T p)

theorem compareAll (one : Single r e) (tuples : EachTuple r e n V W)
    (put : Changes r n V) (back : Counter r e n V W F T)
    (lang : Language r n F)
    (src : FullTable r n V F S) (dst : FullTable r n W F T)
    (cut : ComparisonRow r e n V W F S T) :
    ∀ p, r p F → Compare r e n V W S T p := by
  refine lang.induct (P := Compare r e n V W S T) cut ?_ ?_ ?_ ?_
  · intro i j p hi hj code s t hs ht move
    have values := atoms one tuples hs ht move i j ⟨hi,hj⟩
    rcases code with eq | mem
    · exact ((src.2 s hs).1 i j p ⟨hi,hj,eq⟩).trans
        (values.1.trans ((dst.2 t ht).1 i j p ⟨hi,hj,eq⟩).symm)
    · exact ((src.2 s hs).2.1 i j p ⟨hi,hj,mem⟩).trans
        (values.2.trans ((dst.2 t ht).2.1 i j p ⟨hi,hj,mem⟩).symm)
  · intro a p ha ih code s t hs ht move
    exact ((src.2 s hs).2.2.1 a p ⟨ha,code⟩).trans
      ((not_congr (ih s t hs ht move)).trans
        ((dst.2 t ht).2.2.1 a p ⟨ha,code⟩).symm)
  · intro a b p ha hb ia ib code s t hs ht move
    have ca := ia s t hs ht move
    have cb := ib s t hs ht move
    refine ((src.2 s hs).2.2.2.1 a b p ⟨ha,hb,code⟩).trans
      (Iff.trans ?_ ((dst.2 t ht).2.2.2.1 a b p ⟨ha,hb,code⟩).symm)
    exact ⟨fun f h => cb.mp (f (ca.mpr h)),fun f h => cb.mpr (f (ca.mp h))⟩
  · intro i a p hi ha ih code s t hs ht move
    exact ((src.2 s hs).2.2.2.2 i a p ⟨hi,ha,code⟩).trans
      ((binder one tuples put back hi ha ih hs ht move).trans
        ((dst.2 t ht).2.2.2.2 i a p ⟨hi,ha,code⟩).symm)

/-- Choose t once before the formula quantifier. -/
theorem agree (one : Single r e) (tuples : EachTuple r e n V W)
    (put : Changes r n V) (back : Counter r e n V W F T)
    (lang : Language r n F)
    (src : FullTable r n V F S) (dst : FullTable r n W F T)
    (cut : ComparisonRow r e n V W F S T) :
    Agree r e n V W F S T := by
  intro s hs
  obtain ⟨t,ht,move,_⟩ := tuples s hs
  exact ⟨t,ht,move,fun p hp => compareAll one tuples put back lang src dst cut p hp
    s t hs ht move⟩

theorem formula {m : Nat} {θ : Nat → α} (e n V W F S T : Fin m)
    (map : Maps r (θ e) (θ V) (θ W))
    (tuples : EachTuple r (θ e) (θ n) (θ V) (θ W))
    (put : Changes r (θ n) (θ V))
    (back : Counter r (θ e) (θ n) (θ V) (θ W) (θ F) (θ T))
    (cut : ComparisonRow r (θ e) (θ n) (θ V) (θ W) (θ F) (θ S) (θ T))
    (lang : B.Fm.Holds r θ (B.EmbeddingFormula.language n F).body)
    (src : B.Fm.Holds r θ (B.EmbeddingFormula.tarski n V F S).body)
    (dst : B.Fm.Holds r θ (B.EmbeddingFormula.tarski n W F T).body) :
    B.Fm.Holds r θ (B.EmbeddingFormula.agreement e n V W F S T).body :=
  (H6.Atomic.holds_agreement (r := r) (θ := θ) e n V W F S T).mpr (agree (single map.1) tuples put back
    ((TOP2.holds_language (r := r) (θ := θ) n F).mp lang)
    ((TOP2.holds_tarski (r := r) (θ := θ) n V F S).mp src)
    ((TOP2.holds_tarski (r := r) (θ := θ) n W F T).mp dst) cut)

section Test
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (mapsTo language tarski agreement)
variable {m : Nat} {θ : Nat → α}

/-- The elementary field at arbitrary slots uses the very same three
internal witnesses for both tables and for agreement. -/
theorem holds_elementary (e V W : Fin m) :
    B.Fm.Holds r θ (B.EmbeddingFormula.elementary e V W).body ↔
      Maps r (θ e) (θ V) (θ W) ∧
      ∀ n, InOmega r n → ∃ F S T, Language r n F ∧
        FullTable r n (θ V) F S ∧ FullTable r n (θ W) F T ∧
        Agree r (θ e) n (θ V) (θ W) F S T := by
  let n := fresh m
  let F := u₂ (fresh (m+1))
  let S := u (fresh (m+2))
  let T := fresh (m+3)
  change B.Fm.Holds r θ (conj (mapsTo e V W)
    (univ (arr (natural n) (existsF (existsF (existsF
      (conj (language (u₃ n) F)
        (conj (tarski (u₃ n) (u₄ V) F S)
          (conj (tarski (u₃ n) (u₄ W) F T)
            (agreement (u₄ e) (u₃ n) (u₄ V) (u₄ W) F S T)))))))))).body ↔ _
  simp only [holds_conj,H6.FiniteGraph.holds_maps,holds_univ,holds_arr,holds_natural,
    holds_ex,TOP2.holds_language,TOP2.holds_tarski,H6.Atomic.holds_agreement,
    n,F,S,T,u₄,u₃,u₂,read_new,read_old]

theorem elementary (e V W : Fin m)
    (map : Maps r (θ e) (θ V) (θ W))
    (all : ∀ n, InOmega r n → ∃ F S T, Language r n F ∧
      FullTable r n (θ V) F S ∧ FullTable r n (θ W) F T ∧
      Agree r (θ e) n (θ V) (θ W) F S T) :
    B.Fm.Holds r θ (B.EmbeddingFormula.elementary e V W).body :=
  (holds_elementary e V W).mpr ⟨map,all⟩

end Test

#print axioms changesOfRows
#print axioms internalChanges
#print axioms holds_elementary
#print axioms compareAll
#print axioms agree
#print axioms formula
end LTF.TOP3
