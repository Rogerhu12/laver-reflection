import LTF.TOP2.BranchGrowOrder
import LTF.TOP3.Critical

/-!
# Successor iteration indexed by an internal number

A certificate is any graph which explains each of its entries
by the zero case or a previous entry. It may have additional
entries. Uniqueness at a natural index is proved by induction,
without a finiteness premise about the graph.
-/
namespace LTF.TOP2.Branch.Grow
open LTF.B.ArithGraph (Entry)
variable {α : Type} {r : α → α → Prop} {a n m y z : α}

def Tick (r : α → α → Prop) (a n y : α) :=
  ∃ H, Entry r H n y ∧ ∀ i b, Entry r H i b →
    ((∀ x, ¬ r x i) ∧ b = a) ∨
    ∃ j c, B.IsSucc r j i ∧ B.IsSucc r c b ∧ Entry r H j c

def Successful (r : α → α → Prop) (a n : α) :=
  ∃ y, Tick r a n y ∧ Regular r y ∧ ∀ z, Tick r a n z → z = y

theorem Tick.zero (h : Tick r a n y) (e : ∀ x, ¬ r x n) : y = a := by
  obtain ⟨F,f,rule⟩ := h
  rcases rule n y f with v|⟨j,c,s,_⟩
  · exact v.2
  exact (e j ((s j).mpr (.inr rfl))).elim

theorem start (rows : G.Rows r) (ord : Regular r a) (zero : ∀ x, ¬ r x n) :
    Successful r a n := by
  obtain ⟨p,pair⟩ := rows.op n a
  obtain ⟨H,same⟩ := rows.two p p
  refine ⟨a,⟨H,⟨p,(same p).mpr (.inl rfl),pair⟩,?_⟩,ord,?_⟩
  · rintro i b ⟨q,hq,e⟩
    have eq : q = p := Or.elim ((same q).mp hq) id id
    subst q
    obtain ⟨rfl,rfl⟩ := G.op_unique (p := p) (x := i) (y := b) (a := n) (b := a) e pair
    exact .inl ⟨zero,rfl⟩
  exact fun _ h => h.zero zero

theorem Tick.next (h : Tick r a n y) (rows : G.Rows r)
    (s : B.IsSucc r n m) (t : B.IsSucc r y z) : Tick r a m z := by
  obtain ⟨H,e,rule⟩ := h
  obtain ⟨p,pair⟩ := rows.op m z
  obtain ⟨F,add⟩ := TOP3.Critical.adjoin rows H p
  have lift (j c) (f : Entry r H j c) : Entry r F j c := by
    obtain ⟨q,hq,u⟩ := f
    exact ⟨q,(add q).mpr (.inl hq),u⟩
  refine ⟨F,⟨p,(add p).mpr (.inr rfl),pair⟩,?_⟩
  rintro i b ⟨q,hq,u⟩
  rcases (add q).mp hq with prior|eq
  · rcases rule i b ⟨q,prior,u⟩ with base|⟨j,c,f,g,v⟩
    · exact .inl base
    exact .inr ⟨j,c,f,g,lift j c v⟩
  subst q
  obtain ⟨rfl,rfl⟩ := G.op_unique (p := p) (x := i) (y := b) (a := m) (b := z) u pair
  exact .inr ⟨n,y,s,t,lift n y e⟩

theorem Successful.next (h : Successful r a n) (rows : G.Rows r)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    (asymm : ∀ {x y}, r x y → ¬ r y x)
    (s : B.IsSucc r n m) : Successful r a m := by
  obtain ⟨u,e,ord,unique⟩ := h
  obtain ⟨v,t⟩ := TOP3.Critical.adjoin rows u u
  refine ⟨v,e.next rows s t,ord.next rows t,?_⟩
  rintro b ⟨F,f,rule⟩
  have nm := (s n).mpr (.inr rfl)
  rcases rule m b f with base|⟨j,c,p,q,g⟩
  · exact (base.1 n nm).elim
  have eq : j = n := by
    rcases (s j).mp ((p j).mpr (.inr rfl)) with jn|same
    · exact ((p n).mp nm).elim (fun nj => (asymm jn nj).elim) Eq.symm
    exact same
  subst j
  have cu := unique c ⟨F,g,rule⟩
  subst c
  exact extn (fun z => (q z).trans (t z).symm)

#print axioms start
#print axioms Tick.next
#print axioms Successful.next
end LTF.TOP2.Branch.Grow
