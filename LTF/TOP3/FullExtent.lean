import LTF.TOP3.FullLaws

/-! Exact pointwise agreement of saturated rows on every admissible
future is equivalent to matching. The premise quantifies over all
future rows directly. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q d H X w x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}


variable (G : Graded P raw rank m)
include G

theorem fullIff (base : le h s) (small : lt u s) (a : P.ok u x) (b₁ : P.ok u y) :
    Full p raw u x y ↔
      ∀ j v, Row T h j → le (T.action j u) v → lt v s →
        ∀ z, P.ok v z → (presentIn p raw v z (P.push j x) ↔
          presentIn p raw v z (P.push j y)) := by
  constructor
  · intro e j v row l t z o
    have m := Full.raise G (Full.act G e row (lt_of_le_of_lt l t)) l t
    have r := fullSelf G p o
    exact ⟨presentCongr G base r m,presentCongr G base r (Full.rev G m)⟩
  intro f
  apply introduceFull G
  refine ⟨small,a,b₁,?_⟩
  intro j v row l t
  have low := lt_of_le_of_lt l t
  have left := P.extend (P.valid a row low) l t
  have right := P.extend (P.valid b₁ row low) l t
  constructor
  · intro z k
    exact (f j v row l t z (G.context.rows.member left k)).mp
      (presentRaw G left k)
  intro z k
  obtain ⟨w,s,e⟩ := (f j v row l t z (G.context.rows.member right k)).mpr
    (presentRaw (p := p) G right k)
  exact ⟨w,s,Full.rev G e⟩

#print axioms fullIff
end LTF.TOP3.Command.Heredity.Expiry
