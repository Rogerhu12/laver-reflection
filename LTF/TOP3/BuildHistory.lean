import LTF.TOP3.History
import LTF.TOP3.Check
import LTF.TOP3.Critical

/-! T3-R. Produce a genuine arithmetic list at the specified internal
length. Induction ranges over codes. Object-level successors are needed
one at a time, and need not be chosen by a definable function. -/
namespace LTF.TOP3.Reading
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M]

private def look (a i : M) := ∃ h d, a = pair h d ∧ Gets h i d

private theorem lookDef : Definable₂ (look (M := M)) := by
  unfold Definable₂ look Gets Drops DropClosed mark bit pair S
  definable

private def chain (P : M → Prop) (E : M → M → Prop) (m : M) : Prop :=
  ∀ d, P d → ∃ h b, Gets h (num 0) d ∧ Gets h m b ∧ P b ∧
    ∀ i, lt i m → ∃ x y, Gets h i x ∧ Gets h (S i) y ∧ P x ∧ P y ∧ E x y

variable [IsPA M]

private theorem lookAt (h i d : M) : look (pair h d) i ↔ Gets h i d := by
  constructor
  · rintro ⟨u,v,p,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj p
    exact e
  · exact fun e => ⟨h,d,rfl,e⟩

private theorem chainDef {P : M → Prop} {E : M → M → Prop} (p : Definable P)
    (e : Definable₂ E) : Definable (chain P E) := by
  have dl := lookDef (M := M)
  unfold Definable chain
  simp only [← lookAt]
  unfold pair S
  definable

private theorem walk {P : M → Prop} {E : M → M → Prop} (p : Definable P)
    (e : Definable₂ E) (next : ∀ d, P d → ∃ x, P x ∧ E d x) (m : M) :
    chain P E m := by
  apply induction_on m (chainDef p e)
  · intro d hd
    exact ⟨pair d (num 0),d,gets_first _ _,gets_first _ _,hd,
      fun i hi => (not_lt_zero i hi).elim⟩
  · intro t ih d hd
    obtain ⟨x,hx,step⟩ := next d hd
    obtain ⟨h,b,h0,hb,pb,path⟩ := ih x hx
    refine ⟨pair d h,b,gets_first _ _,gets_next d hb,pb,?_⟩
    intro i hi
    rcases zero_or_succ i with rfl|⟨j,rfl⟩
    · exact ⟨d,x,gets_first _ _,gets_next d h0,hd,hx,step⟩
    have small : lt j t := by
      rcases lt_succ.mp hi with s|s
      · exact lt_trans (lt_succ_self j) s
      · rw [← s]
        exact lt_succ_self j
    obtain ⟨u,v,hu,hv,pu,pv,uv⟩ := path j small
    exact ⟨u,v,gets_next d hu,gets_next d hv,pu,pv,uv⟩

variable {α : Type} {r : α → α → Prop} {a : I.Levels} {ρ : Fin 8 → M}
  (R : Reading a ρ r)

/-- Even for nonstandard m the terminal name is an actual lookup in
the same list that contains the empty set and every successor. -/
theorem buildHistory (m : M) (zero : ∃ z, ∀ x, ¬ r x z)
    (succ : ∀ x, ∃ y, B.IsSucc r x y) :
    ∃ h K, R.History h m K := by
  obtain ⟨E,de,spec⟩ := R.detectSucc
  let P := fun d => sat (ext d ρ) a.upper
  have dp : Definable P := upperDef (a := a) (ρ := ρ)
  have next (d) (hd : P d) : ∃ x, P x ∧ E d x := by
    obtain ⟨x,hx⟩ := (R.typed d).mp hd
    obtain ⟨y,step⟩ := succ x
    obtain ⟨b,hy⟩ := R.onto y
    exact ⟨b,(R.typed b).mpr ⟨y,hy⟩,(spec hx hy).mpr step⟩
  obtain ⟨z,hz⟩ := zero
  obtain ⟨d,hd⟩ := R.onto z
  obtain ⟨h,b,h0,hb,pb,path⟩ := walk dp de next m d ((R.typed d).mpr ⟨z,hd⟩)
  obtain ⟨K,hK⟩ := (R.typed b).mp pb
  refine ⟨h,K,⟨b,hb,hK⟩,⟨z,⟨d,h0,hd⟩,hz⟩,?_⟩
  intro i hi
  obtain ⟨u,v,hu,hv,pu,pv,uv⟩ := path i hi
  obtain ⟨x,hx⟩ := (R.typed u).mp pu
  obtain ⟨y,hy⟩ := (R.typed v).mp pv
  exact ⟨x,y,⟨u,hu,hx⟩,⟨v,hv,hy⟩,(spec hx hy).mp uv⟩

theorem adjoinHistory (m : M) (zero : ∃ z, ∀ x, ¬ r x z) (put : Critical.Adjoin r) :
    ∃ h K, R.History h m K :=
  R.buildHistory m zero (fun x => put x x)

theorem rowsHistory (m : M) (rows : G.Rows r) {x : α} (wf : G.W r x) :
    ∃ h K, R.History h m K := by
  refine R.adjoinHistory m ?_ (Critical.adjoin rows)
  obtain ⟨t,xt,closed⟩ := rows.cover x
  apply Classical.byContradiction
  intro no
  apply wf
  refine ⟨t,xt,?_⟩
  intro v hv
  apply Classical.byContradiction
  intro none
  exact no ⟨v,fun u uv => none ⟨u,closed _ hv _ uv,uv⟩⟩

#print axioms rowsHistory
#print axioms buildHistory
#print axioms adjoinHistory
end LTF.TOP3.Reading
