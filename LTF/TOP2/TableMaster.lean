import LTF.TOP2.TableReliable

/-!
# Recognizing the domain by two syntax constructors

Start with the single separated row of Step. On a code covered by
any partial calculation its entry is the collected value. Hence it
also evaluates a new code as soon as all its children are covered.

For any assignment, a calculation covering p can be extended to the
tautology p → p. Conversely any calculation of that tautology covers p.
The separated row reads the complement of this event at ¬(p → p).
This reduces the domain test to a single entry with a fixed argument.
-/
namespace LTF.TOP2.Table
open LTF.B.ArithGraph (Entry)
open LTF.H6.Atomic (Tagged Node)
open LTF.H6.FiniteGraph (Maps)
variable {α : Type} {r : α → α → Prop} {n V F D S T p s : α}

/-- The domain operations are on subsets of F. The source domains D
and E of competing partial calculations can be arbitrary objects. -/
structure Master (r : α → α → Prop) (n V F S : α) : Prop where
  lang : Language r n F
  read : ∀ p s, Entry r S p s ↔ Step r n V F p s
  overlap : ∀ D A E B, G.Row r (fun p => r p F ∧ Overlap r n V D A E B p)
  insert : ∀ D p, G.Row r (fun q => r q F ∧ (r q D ∨ q = p))
  single : ∀ p, G.Row r (fun q => r q F ∧ q = p)

namespace Master
variable (h : Master r n V F S)
include h

private theorem compare (part : Partial r n V F D T) (hp : r p F)
    (hd : r p D) (s : α) (hs : Maps r s n V) :
    Collected r n V F p s ↔ Entry r T p s := by
  constructor
  · rintro ⟨_,_,E,A,other,he,e⟩
    have same := Partial.compatible h.lang other part (h.overlap E A D T)
    exact (same p hp he hd s hs).mp e
  · exact fun e => ⟨hp,hs,D,T,part,hd,e⟩

/-- In the absence of a legal head the singleton restriction of S
itself is a partial calculation, so a head test is unnecessary. -/
theorem atDone (hp : r p F) (done : Done r n V F p) (s : α) (hs : Maps r s n V) :
    Entry r S p s ↔ Collected r n V F p s := by
  by_cases head : ∃ c : Clause α, c.Valid r n F p
  · obtain ⟨c,v⟩ := head
    obtain ⟨D,T,part,hd⟩ := done
    obtain ⟨down,rule⟩ := part.atCode hd v
    have value := c.fromChildren_iff hs
      (fun a u => h.compare part (v.child u) (down a u))
    exact (step_iff h.read hp v hs).trans
      (value.trans ((rule s hs).symm.trans (h.compare part hp hd s hs).symm))
  · obtain ⟨E,row⟩ := h.single p
    have part : Partial r n V F E S := by
      intro q hq
      have eq : q = p := ((row q).mp hq).2
      subst q
      apply Clause.each_iff.mpr
      exact fun c v => False.elim (head ⟨c,v⟩)
    exact (h.compare part hp ((row p).mpr ⟨hp,rfl⟩) s hs).symm

private theorem partialOn
    (closed : ∀ q, r q D → r q F ∧ ∀ c : Clause α, c.Valid r n F q →
      ∀ a, c.Uses a → r a D ∧ Done r n V F a) :
    Partial r n V F D S := by
  intro q hq
  obtain ⟨hf,down⟩ := closed q hq
  apply Clause.each_iff.mpr
  intro c v
  refine ⟨fun a u => (down c v a u).1,?_⟩
  intro t ht
  exact (step_iff h.read hf v ht).trans
    (c.fromChildren_iff ht (fun a u w hw =>
      (h.atDone (v.child u) (down c v a u).2 w hw).symm))

/-- The extension domain is the represented set F ∩ (D ∪ {p}).
Only children of old codes in F need to remain in D. -/
private theorem extendAt {c : Clause α} (v : c.Valid r n F p)
    (closed : ∀ q, r q F → r q D → ∀ e : Clause α, e.Valid r n F q →
      ∀ a, e.Uses a → r a D ∧ Done r n V F a)
    (known : ∀ a, c.Uses a → r a D ∧ Done r n V F a) :
    ∃ E, Partial r n V F E S ∧ r p E := by
  obtain ⟨E,row⟩ := h.insert D p
  refine ⟨E,h.partialOn ?_,(row p).mpr ⟨v.parent h.lang.1,.inr rfl⟩⟩
  intro q hq
  obtain ⟨hf,inE⟩ := (row q).mp hq
  refine ⟨hf,?_⟩
  intro e w a u
  have old : r a D ∧ Done r n V F a := by
    rcases inE with hd | eq
    · exact closed q hf hd e w a u
    · subst q
      have same := w.unique v
      subst e
      exact known a u
  exact ⟨(row a).mpr ⟨w.child u,.inl old.1⟩,old.2⟩

private theorem tautology {b : α} (hp : r p F)
    (code : Node r 3 b p p) (hs : Maps r s n V) :
    Done r n V F p ↔ Collected r n V F b s := by
  have v : (Clause.imp p p).Valid r n F b := ⟨hp,hp,code⟩
  constructor
  · rintro ⟨D,T,part,hd⟩
    have closed (q : α) (_ : r q F) (hq : r q D) (c : Clause α)
        (w : c.Valid r n F q) (a : α) (u : c.Uses a) :
        r a D ∧ Done r n V F a := by
      have ha := (part.atCode hq w).1 a u
      exact ⟨ha,D,T,part,ha⟩
    have known (a : α) (u : (Clause.imp p p).Uses a) :
        r a D ∧ Done r n V F a := by
      have eq : a = p := (show a = p ∨ a = p from u).elim id id
      subst a
      exact ⟨hd,D,T,part,hd⟩
    obtain ⟨E,other,hb⟩ := h.extendAt v closed known
    exact ⟨v.parent h.lang.1,hs,E,S,other,hb,
      ((other.atCode hb v).2 s hs).mpr (fun t => t)⟩
  · rintro ⟨_,_,D,T,part,hb,_⟩
    exact ⟨D,T,part,(part.atCode hb v).1 p (Or.inl rfl)⟩

theorem detects {b z : α} (hp : r p F)
    (imp : Node r 3 b p p) (neg : Tagged r 2 z b) (hs : Maps r s n V) :
    Done r n V F p ↔ ¬ Entry r S z s := by
  have hb := h.lang.1.2.2.1 p p b ⟨hp,hp,imp⟩
  have v : (Clause.neg b).Valid r n F z := ⟨hb,neg⟩
  have e : Entry r S z s ↔ ¬ Collected r n V F b s :=
    step_iff h.read (v.parent h.lang.1) v hs
  apply (h.tautology hp imp hs).trans
  exact ⟨fun a f => (e.mp f) a,fun f => Classical.byContradiction fun a => f (e.mpr a)⟩

/-- Any assignment suffices to observe the domain. If there are no
assignments the full satisfaction equations hold vacuously. -/
theorem complete (typed : TableDomain r n V F S)
    (domain : ∀ s, Maps r s n V → G.Row r (fun p => r p F ∧ Done r n V F p)) :
    FullTable r n V F S := by
  by_cases existsMap : ∃ s, Maps r s n V
  · obtain ⟨s,hs⟩ := existsMap
    obtain ⟨D,row⟩ := domain s hs
    have small (q : α) (hq : r q D) := ((row q).mp hq).1
    have closed (q : α) (_ : r q F) (hq : r q D) (c : Clause α)
        (v : c.Valid r n F q) (a : α) (u : c.Uses a) :
        r a D ∧ Done r n V F a := by
      obtain ⟨E,T,part,he⟩ := ((row q).mp hq).2
      have done : Done r n V F a := ⟨E,T,part,(part.atCode he v).1 a u⟩
      exact ⟨(row a).mpr ⟨v.child u,done⟩,done⟩
    have gen : Generated r n D := by
      apply generatedFrom small
      intro q c v down
      obtain ⟨E,part,he⟩ := h.extendAt v closed
        (fun a u => ⟨down a u,((row a).mp (down a u)).2⟩)
      exact (row q).mpr ⟨v.parent h.lang.1,E,S,part,he⟩
    have part : Partial r n V F D S :=
      h.partialOn (fun q hq => ⟨small q hq,closed q (small q hq) hq⟩)
    exact part.complete h.lang.1 typed (h.lang.2 D gen)
  · exact ⟨typed,fun s hs => False.elim (existsMap ⟨s,hs⟩)⟩

end Master

#print axioms Master.atDone
#print axioms Master.detects
#print axioms Master.complete
end LTF.TOP2.Table
