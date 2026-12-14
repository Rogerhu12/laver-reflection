import LTF.TOP3.BuildHistory
import LTF.TOP3.Internal

/-!
# The copy of the PA numbers carried by numeral histories

A PA number and the last object in a history have a definable relation
on labels. The history may use a different representative for the same
object at every position. Neither the number nor the history is confined
to the parameter of the trial.
-/
namespace LTF.TOP3.Reading
open LTF.A.Model
open LTF.B.ArithGraph (InOmega)
variable {M α : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} (R : Reading a ρ r)

def Numeral (m : M) (x : α) := ∃ h, R.History h m x

private def lookupCell (a i : M) := ∃ h d, a = pair h d ∧ Gets h i d

private theorem lookupCellDef : Definable₂ (lookupCell (M := M)) := by
  unfold Definable₂ lookupCell Gets Drops DropClosed mark bit pair S
  definable

private theorem lookupCellAt (h i d : M) : lookupCell (pair h d) i ↔ Gets h i d := by
  constructor
  · rintro ⟨u,v,p,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj p
    exact e
  · exact fun e => ⟨h,d,rfl,e⟩

private def path (ok z : M → Prop) (same step : M → M → Prop) (m d : M) :=
  ∃ h b, Gets h m b ∧ ok b ∧ same d b ∧
    (∃ c, Gets h (num 0) c ∧ ok c ∧ z c) ∧
    ∀ i, lt i m → ∃ u v,
      Gets h i u ∧ Gets h (S i) v ∧ ok u ∧ ok v ∧ step u v

private theorem pathDef {ok z : M → Prop} {same step : M → M → Prop}
    (p : Definable ok) (q : Definable z) (e : Definable₂ same) (s : Definable₂ step) :
    Definable₂ (path ok z same step) := by
  have dl := lookupCellDef (M := M)
  unfold Definable₂ path
  simp only [← lookupCellAt]
  unfold pair S
  definable

theorem numeralDef :
    ∃ p : M → M → Prop, Definable₂ p ∧ ∀ m {d x}, R.link d x → (p m d ↔ R.Numeral m x) := by
  obtain ⟨z,dz,empty⟩ := R.detectEmpty
  obtain ⟨s,ds,step⟩ := R.detectSucc
  obtain ⟨e,de,same⟩ := detectOfShown (R := R) (P := Eq)
    (Shown.same (Name.slot R 0) (Name.slot R 1))
  have dom := upperDef (a := a) (ρ := ρ)
  refine ⟨_,pathDef dom dz de ds,?_⟩
  intro m d X name
  constructor
  · rintro ⟨h,b,last,hb,eq,⟨c,first,hc,zero⟩,next⟩
    obtain ⟨Y,hy⟩ := (R.typed _).mp hb
    obtain ⟨Z,hz⟩ := (R.typed _).mp hc
    have out := (same name hy).mp eq
    subst Y
    refine ⟨h,⟨b,last,hy⟩,⟨Z,⟨c,first,hz⟩,(empty hz).mp zero⟩,?_⟩
    intro i hi
    obtain ⟨u,v,left,right,hu,hv,test⟩ := next i hi
    obtain ⟨U,hU⟩ := (R.typed _).mp hu
    obtain ⟨V,hV⟩ := (R.typed _).mp hv
    exact ⟨U,V,⟨u,left,hU⟩,⟨v,right,hV⟩,(step hU hV).mp test⟩
  · rintro ⟨h,t⟩
    obtain ⟨b,last,hb⟩ := t.last
    obtain ⟨Z,⟨c,first,hc⟩,zero⟩ := t.first
    refine ⟨h,b,last,(R.typed _).mpr ⟨X,hb⟩,(same name hb).mpr rfl,
      ⟨c,first,(R.typed _).mpr ⟨Z,hc⟩,(empty hc).mpr zero⟩,?_⟩
    intro i hi
    obtain ⟨U,V,⟨u,left,hu⟩,⟨v,right,hv⟩,test⟩ := t.next i hi
    exact ⟨u,v,left,right,(R.typed _).mpr ⟨U,hu⟩,(R.typed _).mpr ⟨V,hv⟩,
      (step hu hv).mpr test⟩

variable {R} {X Y : α} {m h k : M}

theorem Numeral.natural (t : R.Numeral m X) : InOmega r X := by
  obtain ⟨_,u⟩ := t
  exact R.inOmega u

theorem Numeral.zero (R : Reading a ρ r) (z : ∀ x, ¬ r x X) :
    R.Numeral (num 0) X := by
  obtain ⟨b,hb⟩ := R.onto X
  have c : R.Cell (pair b (num 0)) (num 0) X := ⟨b,gets_first _ _,hb⟩
  exact ⟨_,c,⟨X,c,z⟩,fun i hi => (not_lt_zero i hi).elim⟩

theorem History.unique (p : R.History h m X) (q : R.History k m Y)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y) : X = Y := by
  obtain ⟨e,de,same⟩ := detectOfShown (R := R) (P := Eq)
    (Shown.same (Name.slot R 0) (Name.slot R 1))
  let P := fun i => le i m → ∀ b c, Gets h i b → Gets k i c → e b c
  have d : Definable P := by
    have dh := gets_def h
    have dk := gets_def k
    unfold P le
    definable
  have init : P (num 0) := by
    intro _ b c b0 c0
    obtain ⟨z,⟨v,hv,zv⟩,hz⟩ := p.first
    obtain ⟨t,⟨w,hw,tw⟩,ht⟩ := q.first
    rw [gets_unique b0 hv,gets_unique c0 hw]
    exact (same zv tw).mpr (extn (fun j => ⟨fun h => (hz j h).elim,fun h => (ht j h).elim⟩))
  have next (i : M) (ih : P i) : P (S i) := by
    intro small b c hb hc
    have low := lt_of_lt_of_le (lt_succ_self i) small
    obtain ⟨x,u,⟨d,hd,xd⟩,⟨f,hf,uf⟩,xu⟩ := p.next i low
    obtain ⟨y,v,⟨g,hg,yg⟩,⟨w,hw,vw⟩,yv⟩ := q.next i low
    have eq := (same xd yg).mp (ih (le_of_lt low) d g hd hg)
    subst y
    rw [gets_unique hb hf,gets_unique hc hw]
    exact (same uf vw).mpr (extn (fun j => (xu j).trans (yv j).symm))
  obtain ⟨b,hb,xb⟩ := p.last
  obtain ⟨c,hc,yc⟩ := q.last
  exact (same xb yc).mp (induction_on m d init next (le_refl m) b c hb hc)

theorem Numeral.unique (p : R.Numeral m X) (q : R.Numeral m Y)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y) : X = Y := by
  obtain ⟨_,u⟩ := p
  obtain ⟨_,v⟩ := q
  exact u.unique v extn

theorem Numeral.step (p : R.Numeral m X) (s : B.IsSucc r X Y)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    (put : Critical.Adjoin r) : R.Numeral (S m) Y := by
  obtain ⟨h,u⟩ := p
  obtain ⟨z,_,empty⟩ := u.first
  obtain ⟨k,V,v⟩ := R.adjoinHistory (S m) ⟨z,empty⟩ put
  obtain ⟨x,y,cell,last,step⟩ := v.next m (lt_succ_self _)
  have prev : R.History k m x :=
    ⟨cell,v.first,fun i hi => v.next i (lt_trans hi (lt_succ_self _))⟩
  have eq := u.unique prev extn
  subst x
  have top := R.cellUnique last v.last
  subst y
  have fin : V = Y := extn (fun j => (step j).trans (s j).symm)
  exact fin ▸ (show R.Numeral (S m) V from ⟨k,v⟩)

#print axioms numeralDef
#print axioms Numeral.unique
#print axioms Numeral.step
end LTF.TOP3.Reading
