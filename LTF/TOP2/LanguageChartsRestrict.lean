import LTF.TOP2.LanguageChartsProject

/-!
# Projecting a chart onto two colors

The subfamily test uses upward closure only inside an independent
bounded family. Requiring the projected chart to omit exactly as many
labels in each retained color prevents spurious smaller witnesses.
-/
namespace LTF.TOP2.RangeCut.Chart
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {W V U A s t u x y : α} {m i j : Nat}
    {C : Chart r W V}

def Gaps (r : α → α → Prop) (two : Bool) (A s : α) :=
  match two with
  | false => OneGap r A s
  | true => TwoGaps r A s ∧ ¬ OneGap r A s

theorem twoOnly (h : TwoGaps r A s) (hx : Missing r A s x)
    (hy : Missing r A s y) (ne : x ≠ y) {z : α} (hz : Missing r A s z) :
    z = x ∨ z = y := by
  obtain ⟨a,b,law⟩ := h
  rcases (law x).mp hx with ex|ex <;> rcases (law y).mp hy with ey|ey
  · exact (ne (ex.trans ey.symm)).elim
  · exact ((law z).mp hz).elim (fun e => .inl (e.trans ex.symm)) (fun e => .inr (e.trans ey.symm))
  · exact ((law z).mp hz).elim (fun e => .inr (e.trans ey.symm)) (fun e => .inl (e.trans ex.symm))
  · exact (ne (ex.trans ey.symm)).elim

theorem Gaps.preserves {two : Bool} (a : Gaps r two A s) (b : Gaps r two A t)
    (sub : SubsetOf r t s) (z : α) (za : r z A) (zs : r z s) : r z t := by
  have keep (x : α) (h : Missing r A s x) : Missing r A t x :=
    ⟨h.1,fun hit => h.2 (sub x hit)⟩
  apply Classical.byContradiction
  intro no
  have gap : Missing r A t z := ⟨za,no⟩
  cases two with
  | false =>
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    have hit := (hx x).mpr rfl
    have e := ((hy z).mp gap).trans ((hy x).mp (keep x hit)).symm
    exact hit.2 (e ▸ zs)
  | true =>
    obtain ⟨⟨x,y,law⟩,more⟩ := a
    have ne : x ≠ y := by
      intro e
      subst y
      exact more ⟨x,fun p => (law p).trans ⟨fun h => h.elim id id,Or.inl⟩⟩
    have hx := (law x).mpr (.inl rfl)
    have hy := (law y).mpr (.inr rfl)
    rcases twoOnly b.1 (keep _ hx) (keep _ hy) ne gap with e|e
    · exact hx.2 (e ▸ zs)
    · exact hy.2 (e ▸ zs)

theorem Gaps.restrict {two : Bool} (a : Gaps r two A s)
    (agree : ∀ z, r z A → (r z t ↔ r z s)) : Gaps r two A t := by
  have eq : Missing r A t = Missing r A s := by
    funext z
    exact propext ⟨fun h => ⟨h.1,fun bad => h.2 ((agree z h.1).mpr bad)⟩,
      fun h => ⟨h.1,fun bad => h.2 ((agree z h.1).mp bad)⟩⟩
  cases two <;> simp only [Gaps,OneGap,TwoGaps,eq] at a ⊢ <;> exact a

theorem gapsRow (f : Independent r W U) (b : C.Block m U)
    (hi : i < m) (two : Bool) :
    Rep r W (fun s => SubsetOf r s U ∧ Gaps r two (C.color i) s) := by
  have one := C.data.oneGap C.prev C.asymm f (b.sub hi)
  cases two with
  | false => exact one
  | true =>
    have both := C.data.twoGaps C.prev C.asymm f (b.sub hi)
    apply (C.data.both both (C.data.compl one)).congr
    intro s _
    exact ⟨fun h => ⟨h.1.1,h.1.2,fun e => h.2 ⟨h.1.1,e⟩⟩,
      fun h => ⟨⟨h.1,h.2.1⟩,fun e => h.2.2 e.2⟩⟩

def Restricted (C : Chart r W V) (i j : Nat) (s t : α) :=
  ∀ a, r a t ↔ r a s ∧ (r a (C.color i) ∨ r a (C.color j))

theorem Restricted.left (h : C.Restricted i j s t) (a : α) (ha : r a (C.color i)) :
    r a t ↔ r a s := (h a).trans ⟨And.left,fun e => ⟨e,.inl ha⟩⟩

theorem Restricted.right (h : C.Restricted i j s t) (a : α) (ha : r a (C.color j)) :
    r a t ↔ r a s := (h a).trans ⟨And.left,fun e => ⟨e,.inr ha⟩⟩

theorem projection (C : Chart r W V) (i j : Nat) (hs : r s W) :
    ∃ t, C.Restricted i j s t :=
  C.data.trim (C.data.either (C.data.mem (C.color i)) (C.data.mem (C.color j)))
    (C.data.rank.closed s hs)

theorem restrictedRow (f : Independent r W U) (b : C.Block m U)
    (hi : i < m) (hj : j < m) (two : Bool) {P : α → Prop} (test : Rep r W P) :
    ∃ D, ∀ s t, SubsetOf r s U → OneGap r (C.color i) s →
      Gaps r two (C.color j) s → C.Restricted i j s t → (r s D ↔ P t) := by
  let d := C.data
  obtain ⟨B,join⟩ := d.rows.join (C.color i) (C.color j)
  obtain ⟨A,row⟩ := d.both (d.sub B) (d.both (gapsRow f b hi false)
    (d.both (gapsRow f b hj two) test))
  obtain ⟨D,up⟩ := d.up C.prev C.asymm U f.inside f.free f.off A
  refine ⟨D,?_⟩
  intro s t sub one gaps proj
  have first : Gaps r false (C.color i) s := one
  have sw := d.rank.containSubset f.inside sub
  constructor
  · intro hit
    obtain ⟨_,_,u,ua,le⟩ := (up s).mp hit
    obtain ⟨_,ub,⟨_,left⟩,⟨_,right⟩,yes⟩ := (row u).mp ua
    have eq : u = t := by
      apply d.extn
      intro a
      refine ⟨fun h => (proj a).mpr ⟨le a h,(join a).mp (ub a h)⟩,?_⟩
      intro h
      obtain ⟨hs,ci|cj⟩ := (proj a).mp h
      · exact first.preserves left le a ci hs
      · exact gaps.preserves right le a cj hs
    exact eq ▸ yes
  · intro yes
    have ts : SubsetOf r t s := fun a h => ((proj a).mp h).1
    have tu : SubsetOf r t U := fun a h => sub a (ts a h)
    have tb : SubsetOf r t B := fun a h => (join a).mpr ((proj a).mp h).2
    exact (up s).mpr ⟨sw,sub,t,(row t).mpr ⟨d.rank.containSubset f.inside tu,
      tb,⟨tu,first.restrict proj.left⟩,⟨tu,gaps.restrict proj.right⟩,yes⟩,ts⟩

def Shared (C : Chart r W V) (i j : Nat) (s : α) :=
  ∃ x : Point r V, ¬ r (C.tag i x) s ∧ ¬ r (C.tag j x) s

theorem sharedRow (f : Independent r W U) (b : C.Block m U)
    (hi : i < m) (hj : j < m) (two : Bool) :
    ∃ D, ∀ s, SubsetOf r s U → OneGap r (C.color i) s →
      Gaps r two (C.color j) s → (r s D ↔ C.Shared i j s) := by
  have test := C.data.independentExtension C.prev C.asymm (C.data.mem V)
  obtain ⟨D,law⟩ := restrictedRow f b hi hj two test
  refine ⟨D,?_⟩
  intro s sub one gaps
  obtain ⟨t,proj⟩ := C.projection i j (C.data.rank.containSubset f.inside sub)
  refine (law s t sub one gaps proj).trans ⟨?_,?_⟩
  · rintro ⟨_,x,_,xv,away⟩
    let z : Point r V := ⟨x,xv⟩
    exact ⟨z,fun h => (away _ ((proj.left _ (C.tagged i z)).mpr h)).2
      ((C.member i z z).mpr rfl),
      fun h => (away _ ((proj.right _ (C.tagged j z)).mpr h)).2
      ((C.member j z z).mpr rfl)⟩
  · rintro ⟨x,mi,mj⟩
    have tu : SubsetOf r t U := fun a h => sub a ((proj a).mp h).1
    refine ⟨f.free.sub tu,x.val,C.data.rank.closed _ C.below _ x.property,x.property,?_⟩
    intro a ha
    obtain ⟨hs,z|z⟩ := (proj a).mp ha
    · obtain ⟨y,rfl⟩ := (C.labels i a).mp z
      exact ⟨fun hit => C.outside i y (C.closed _ x.property _ hit),
        fun hit => mi (congrArg (C.tag i) ((C.member i x y).mp hit).symm ▸ hs)⟩
    · obtain ⟨y,rfl⟩ := (C.labels j a).mp z
      exact ⟨fun hit => C.outside j y (C.closed _ x.property _ hit),
        fun hit => mj (congrArg (C.tag j) ((C.member j x y).mp hit).symm ▸ hs)⟩

theorem equal (C : Chart r W V) (hi : i < m) (hj : j < m) :
    C.Select m (fun v => (v i).val = (v j).val) := by
  obtain ⟨U,f,b⟩ := C.frame m
  obtain ⟨D,law⟩ := sharedRow f b hi hj false
  refine ⟨D,?_⟩
  intro v s h
  refine (law s (h.small b) (h.one hi) (h.one hj)).trans ⟨?_,?_⟩
  · rintro ⟨x,mi,mj⟩
    have ei : x = v i := Classical.byContradiction fun e => mi ((h.atTag hi _).mpr e)
    have ej : x = v j := Classical.byContradiction fun e => mj ((h.atTag hj _).mpr e)
    exact congrArg Subtype.val (ei.symm.trans ej)
  · intro e
    exact ⟨v i,fun h' => (h.atTag hi _).mp h' rfl,
      fun h' => (h.atTag hj _).mp h' (Subtype.ext e)⟩

#print axioms restrictedRow
#print axioms sharedRow
#print axioms equal
end LTF.TOP2.RangeCut.Chart
