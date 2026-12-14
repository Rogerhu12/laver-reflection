import LTF.TOP2.LanguageLocalCore

/-!
# Assignments and their updates in a transitive ambient rank

On members of X the graph condition agrees in both directions.
An update quantifier is absolute once every assignment has a name
in X. The hypothesis covers every assignment at the internal width,
including updates that were not selected in advance.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
variable {α : Type} {r : α → α → Prop} {X : α}

namespace Transitive
variable (cl : G.Closed r X)
include cl

theorem inside_entry (s i a : Point r X) :
    Entry (Inside r X) s i a ↔ Entry r s.val i.val a.val := by
  constructor
  · rintro ⟨p,ps,h⟩
    exact ⟨p.val,ps,(inside_pair cl p i a).mp h⟩
  · rintro ⟨p,ps,h⟩
    let z : Point r X := ⟨p,cl _ s.property p ps⟩
    exact ⟨z,ps,(inside_pair cl z i a).mpr h⟩

private theorem coordinates (s : Point r X) {i a : α} (e : Entry r s.val i a) :
    r i X ∧ r a X := by
  obtain ⟨p,ps,h⟩ := e
  exact components cl (cl _ s.property p ps) h

theorem inside_maps (s n V : Point r X) :
    Maps (Inside r X) s n V ↔ Maps r s.val n.val V.val := by
  constructor
  · rintro ⟨⟨pairs,total⟩,values⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p ps
      let z : Point r X := ⟨p,cl _ s.property p ps⟩
      obtain ⟨i,a,hi,h⟩ := pairs z ps
      exact ⟨i.val,a.val,hi,(inside_pair cl z i a).mp h⟩
    · intro i hi
      let j : Point r X := ⟨i,cl _ n.property i hi⟩
      obtain ⟨a,e,one⟩ := total j hi
      refine ⟨a.val,(inside_entry cl s j a).mp e,fun b h => ?_⟩
      let t : Point r X := ⟨b,(coordinates cl s h).2⟩
      exact congrArg Subtype.val (one t ((inside_entry cl s j t).mpr h))
    · intro i a e
      obtain ⟨hi,ha⟩ := coordinates cl s e
      exact values ⟨i,hi⟩ ⟨a,ha⟩ ((inside_entry cl s ⟨i,hi⟩ ⟨a,ha⟩).mpr e)
  · rintro ⟨⟨pairs,total⟩,values⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p ps
      obtain ⟨i,a,hi,h⟩ := pairs p.val ps
      obtain ⟨iw,aw⟩ := components cl p.property h
      exact ⟨⟨i,iw⟩,⟨a,aw⟩,hi,(inside_pair cl p ⟨i,iw⟩ ⟨a,aw⟩).mpr h⟩
    · intro i hi
      obtain ⟨a,e,one⟩ := total i.val hi
      let t : Point r X := ⟨a,(coordinates cl s e).2⟩
      exact ⟨t,(inside_entry cl s i t).mpr e,fun b h =>
        Subtype.ext (one b.val ((inside_entry cl s i b).mp h))⟩
    · exact fun i a e => values i.val a.val ((inside_entry cl s i a).mp e)

theorem inside_agrees (i s t : Point r X) :
    AgreesOff (Inside r X) i s t ↔ AgreesOff r i.val s.val t.val := by
  constructor
  · rintro h j a ⟨ne,e⟩
    obtain ⟨hj,ha⟩ := coordinates cl s e
    let k : Point r X := ⟨j,hj⟩
    let b : Point r X := ⟨a,ha⟩
    exact (inside_entry cl t k b).mp (h k b ⟨fun eq => ne (congrArg Subtype.val eq),
      (inside_entry cl s k b).mpr e⟩)
  · rintro h j a ⟨ne,e⟩
    exact (inside_entry cl t j a).mpr (h j.val a.val
      ⟨fun eq => ne (Subtype.ext eq),(inside_entry cl s j a).mp e⟩)

/-- Used for both the equation over one table and the equation over
the collection of all partial calculations. -/
theorem inside_updates (n V i s : Point r X)
    (low : ∀ t, Maps r t n.val V.val → r t X)
    {P : Point r X → Prop} {Q : α → Prop}
    (test : ∀ t : Point r X, P t ↔ Q t.val) :
    (∀ t, Maps (Inside r X) t n V ∧ AgreesOff (Inside r X) i s t → P t) ↔
      ∀ t, Maps r t n.val V.val ∧ AgreesOff r i.val s.val t → Q t := by
  constructor
  · rintro h t ⟨map,agree⟩
    let u : Point r X := ⟨t,low t map⟩
    exact (test u).mp (h u ⟨(inside_maps cl u n V).mpr map,
      (inside_agrees cl i s u).mpr agree⟩)
  · rintro h t ⟨map,agree⟩
    exact (test t).mpr (h t.val ⟨(inside_maps cl t n V).mp map,
      (inside_agrees cl i s t).mp agree⟩)

/-- The two values of an atomic test are bounded by the graph. -/
theorem inside_values (s i j : Point r X)
    {P : Point r X → Point r X → Prop} {Q : α → α → Prop}
    (test : ∀ x y : Point r X, P x y ↔ Q x.val y.val) :
    (∃ x y, Entry (Inside r X) s i x ∧ Entry (Inside r X) s j y ∧ P x y) ↔
      ∃ x y, Entry r s.val i.val x ∧ Entry r s.val j.val y ∧ Q x y := by
  constructor
  · rintro ⟨x,y,e,f,h⟩
    exact ⟨x.val,y.val,(inside_entry cl s i x).mp e,(inside_entry cl s j y).mp f,(test x y).mp h⟩
  · rintro ⟨x,y,e,f,h⟩
    let a : Point r X := ⟨x,(coordinates cl s e).2⟩
    let b : Point r X := ⟨y,(coordinates cl s f).2⟩
    exact ⟨a,b,(inside_entry cl s i a).mpr e,(inside_entry cl s j b).mpr f,(test a b).mpr h⟩

end Transitive

variable (d : Data r X)
include d

theorem inside_entry (s i a : Point r X) :
    Entry (Inside r X) s i a ↔ Entry r s.val i.val a.val :=
  Transitive.inside_entry d.rank.closed s i a

theorem inside_maps (s n V : Point r X) :
    Maps (Inside r X) s n V ↔ Maps r s.val n.val V.val :=
  Transitive.inside_maps d.rank.closed s n V

theorem inside_agrees (i s t : Point r X) :
    AgreesOff (Inside r X) i s t ↔ AgreesOff r i.val s.val t.val :=
  Transitive.inside_agrees d.rank.closed i s t

theorem inside_updates (n V i s : Point r X)
    (low : ∀ t, Maps r t n.val V.val → r t X)
    {P : Point r X → Prop} {Q : α → Prop}
    (test : ∀ t : Point r X, P t ↔ Q t.val) :
    (∀ t, Maps (Inside r X) t n V ∧ AgreesOff (Inside r X) i s t → P t) ↔
      ∀ t, Maps r t n.val V.val ∧ AgreesOff r i.val s.val t → Q t :=
  Transitive.inside_updates d.rank.closed n V i s low (P := P) (Q := Q) test

theorem inside_values (s i j : Point r X)
    {P : Point r X → Point r X → Prop} {Q : α → α → Prop}
    (test : ∀ x y : Point r X, P x y ↔ Q x.val y.val) :
    (∃ x y, Entry (Inside r X) s i x ∧ Entry (Inside r X) s j y ∧ P x y) ↔
      ∃ x y, Entry r s.val i.val x ∧ Entry r s.val j.val y ∧ Q x y :=
  Transitive.inside_values d.rank.closed s i j (P := P) (Q := Q) test

#print axioms inside_entry
#print axioms inside_maps
#print axioms inside_agrees
#print axioms inside_updates
#print axioms inside_values
end LTF.TOP2.RangeCut
