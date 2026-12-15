import LTF.CHOICE.TapeMasterDef

namespace LTF.CHOICE.Lift.Indexed.Data
open LTF.G LTF.A.Model LTF.RULES LTF.DESCENT Iteration
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
variable {d : Data w} {i : M} {c : X} {P Q : Poset w.mem}

theorem matchesOrder (B : Collapse.Sets w.mem) (level : ∀ x, d.level i x ↔ x = c)
    (report : Reports w.mem d.history c P) (a b : X) :
    d.order i a b ↔ a = P.base ∧ b = P.graph := by
  constructor
  · rintro ⟨x,z,q,t,o⟩
    rw [(level _).mp q] at t
    exact report.same ⟨z,t,o⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨z,t,o⟩ := Reports.get B report
  exact ⟨_,_,(level _).mpr rfl,t,o⟩

theorem matchesMember (B : Collapse.Sets w.mem) (level : ∀ x, d.level i x ↔ x = c)
    (report : Reports w.mem d.history c P) (x : X) :
    d.member i x ↔ w.mem x P.base := by
  simp only [member,matchesOrder B level report]
  exact ⟨fun ⟨_,_,⟨e,_⟩,m⟩ => e ▸ m,fun m => ⟨_,_,⟨rfl,rfl⟩,m⟩⟩

theorem matchesBelow (B : Collapse.Sets w.mem) (level : ∀ x, d.level i x ↔ x = c)
    (report : Reports w.mem d.history c P) (x y : X) :
    d.below i x y ↔ Reads w.mem P.graph x y := by
  simp only [below,matchesOrder B level report]
  exact ⟨fun ⟨_,_,⟨_,e⟩,m⟩ => e ▸ m,fun m => ⟨_,_,⟨rfl,rfl⟩,m⟩⟩

theorem test (B : Collapse.Sets w.mem) (level : ∀ x, d.level i x ↔ x = c)
    {b : X} (level' : ∀ x, d.level (S i) x ↔ x = b)
    (first : Reports w.mem d.history c P) (second : Reports w.mem d.history b Q)
    (cut : Projection P.order Q.order) (image : P.Cond → Q.Cond)
    (trim : ∀ t : Q.Cond, Stock.Trim w.mem c t.val (cut.down t).val)
    (act : ∀ (p : P.Cond) y, d.shift p.val y ↔ (image p).val = y) :
    d.master i ↔ ∃ q, Aligned cut image q := by
  simp only [master,matchesMember B level first,matchesMember B level' second,
    matchesBelow B level first,matchesBelow B level' second]
  have read (t : Q.Cond) (y) : d.prefixAt i t.val y ↔ (cut.down t).val = y := by
    constructor
    · rintro ⟨x,m,k⟩
      rw [(level x).mp m] at k
      exact (trim t).unique B k
    rintro rfl
    exact ⟨_,(level _).mpr rfl,trim t⟩
  constructor
  · rintro ⟨q,m,h⟩
    refine ⟨⟨q,m⟩,?_⟩
    intro t p l k u a
    obtain ⟨v,f,g,z,b,c⟩ := h t.val p.val t.property p.property l
      ⟨_,(read t _).mpr rfl,k⟩ u.val u.property a
    rw [← (act p z).mp b] at c
    exact ⟨⟨v,f⟩,g,c⟩
  rintro ⟨q,h⟩
  refine ⟨q.val,q.property,?_⟩
  rintro t p a b l ⟨x,d,e⟩ u m k
  rw [← (read ⟨t,a⟩ x).mp d] at e
  obtain ⟨v,f,g⟩ := h ⟨t,a⟩ ⟨p,b⟩ l e ⟨u,m⟩ k
  exact ⟨v.val,v.property,f,_,(act ⟨p,b⟩ _).mpr rfl,g⟩

#print axioms test
end LTF.CHOICE.Lift.Indexed.Data
