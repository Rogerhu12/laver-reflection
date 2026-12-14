import LTF.TOP2.Language

/-!
# Least syntax by a single separation

A constructor-closed bound allows the internal language to be formed by
taking the elements of that bound common to every constructor-closed
object. Induction on the result uses a row for the particular predicate
being proved, without assuming external well-foundedness of the codes.
-/
namespace LTF.TOP2
open LTF.H6.Atomic (Tagged Node)
variable {α : Type} {r : α → α → Prop} {n F C : α}

/-- Membership in a language is completely determined by the width. -/
theorem Language.mem_iff (h : Language r n F) (p : α) :
    r p F ↔ ∀ G, Generated r n G → r p G :=
  ⟨fun e G g => h.2 G g p e,fun e => e F h.1⟩

theorem Language.same (h : Language r n F) (g : Language r n C) (p : α) :
    r p F ↔ r p C :=
  (h.mem_iff p).trans (g.mem_iff p).symm

/-- The bound only needs to be closed. The leastness comparison still
runs over every ambient object, including those outside the bound. -/
theorem language_iff_row (closed : Generated r n C) :
    Language r n F ↔ ∀ p, r p F ↔ r p C ∧ ∀ G, Generated r n G → r p G := by
  constructor
  · intro h p
    exact ⟨fun x => ⟨h.2 C closed p x,(h.mem_iff p).mp x⟩,fun x => x.2 F h.1⟩
  · intro row
    have put (p : α) (h : ∀ G, Generated r n G → r p G) : r p F :=
      (row p).mpr ⟨h C closed,h⟩
    refine ⟨⟨?_,?_,?_,?_⟩,fun G g p e => ((row p).mp e).2 G g⟩
    · exact fun i j p e => put p (fun _ g => g.1 i j p e)
    · rintro a p ⟨ha,code⟩
      exact put p (fun G g => g.2.1 a p ⟨((row a).mp ha).2 G g,code⟩)
    · rintro a b p ⟨ha,hb,code⟩
      exact put p (fun G g => g.2.2.1 a b p
        ⟨((row a).mp ha).2 G g,((row b).mp hb).2 G g,code⟩)
    · rintro i a p ⟨hi,ha,code⟩
      exact put p (fun G g => g.2.2.2 i a p ⟨hi,((row a).mp ha).2 G g,code⟩)

theorem languageOfRow (closed : Generated r n C)
    (cut : G.Row r (fun p => r p C ∧ ∀ G, Generated r n G → r p G)) :
    ∃ F, Language r n F := by
  obtain ⟨F,row⟩ := cut
  exact ⟨F,(language_iff_row closed).mpr row⟩

/-- Only one separation instance is needed per induction predicate. -/
theorem Language.induct (h : Language r n F) {P : α → Prop}
    (cut : G.Row r (fun p => r p F ∧ P p))
    (atom : ∀ i j p, r i n → r j n → (Node r 0 p i j ∨ Node r 1 p i j) → P p)
    (neg : ∀ a p, r a F → P a → Tagged r 2 p a → P p)
    (imp : ∀ a b p, r a F → r b F → P a → P b → Node r 3 p a b → P p)
    (all : ∀ i a p, r i n → r a F → P a → Node r 4 p i a → P p) :
    ∀ p, r p F → P p := by
  obtain ⟨D,row⟩ := cut
  have gen : Generated r n D := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro i j p ⟨hi,hj,code⟩
      exact (row p).mpr ⟨h.1.1 i j p ⟨hi,hj,code⟩,atom i j p hi hj code⟩
    · rintro a p ⟨ha,code⟩
      obtain ⟨aF,pa⟩ := (row a).mp ha
      exact (row p).mpr ⟨h.1.2.1 a p ⟨aF,code⟩,neg a p aF pa code⟩
    · rintro a b p ⟨ha,hb,code⟩
      obtain ⟨aF,pa⟩ := (row a).mp ha
      obtain ⟨bF,pb⟩ := (row b).mp hb
      exact (row p).mpr ⟨h.1.2.2.1 a b p ⟨aF,bF,code⟩,imp a b p aF bF pa pb code⟩
    · rintro i a p ⟨hi,ha,code⟩
      obtain ⟨aF,pa⟩ := (row a).mp ha
      exact (row p).mpr ⟨h.1.2.2.2 i a p ⟨hi,aF,code⟩,all i a p hi aF pa code⟩
  exact fun p hp => ((row p).mp (h.2 D gen p hp)).2

/-- The five alternatives for the outermost constructor. Every child
used in an alternative belongs to the same language. -/
def Head (r : α → α → Prop) (n F p : α) :=
  (∃ i j, r i n ∧ r j n ∧ (Node r 0 p i j ∨ Node r 1 p i j)) ∨
  (∃ a, r a F ∧ Tagged r 2 p a) ∨
  (∃ a b, r a F ∧ r b F ∧ Node r 3 p a b) ∨
  (∃ i a, r i n ∧ r a F ∧ Node r 4 p i a)

theorem Language.head_iff (h : Language r n F)
    (cut : G.Row r (fun p => r p F ∧ Head r n F p)) (p : α) :
    r p F ↔ Head r n F p := by
  constructor
  · exact h.induct (P := Head r n F) cut
      (fun i j _ u v d => .inl ⟨i,j,u,v,d⟩)
      (fun a _ u _ d => .inr (.inl ⟨a,u,d⟩))
      (fun a b _ u v _ _ d => .inr (.inr (.inl ⟨a,b,u,v,d⟩)))
      (fun i a _ u v _ d => .inr (.inr (.inr ⟨i,a,u,v,d⟩))) p
  · rintro (⟨i,j,e⟩ | ⟨a,e⟩ | ⟨a,b,e⟩ | ⟨i,a,e⟩)
    · exact h.1.1 i j p e
    · exact h.1.2.1 a p e
    · exact h.1.2.2.1 a b p e
    · exact h.1.2.2.2 i a p e

#print axioms languageOfRow
#print axioms Language.induct
#print axioms Language.head_iff
end LTF.TOP2
