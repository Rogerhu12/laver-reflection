import LTF.CHOICE.Scope
import LTF.CHOICE.Orbit

namespace LTF.CHOICE
open G A.Model DESCENT TOP3.Separator
variable {M X : Type} [Ops M] [IsPA M]

def StrongAt {r : X → X → Prop} (B : Base r) (a : X) :=
  Limit r a ∧ ∀ x, r x (B.stage a) → Collapse.RegularOn r x a

theorem regularFormula {r : X → X → Prop} :
    Poset.Binary r (Collapse.RegularOn r) := by
  intro Γ instScope x d hx hd
  unfold Collapse.RegularOn
  apply TypedPure.all
  apply TypedPure.imp (Collapse.mapsPure .top (.wk hx) (.wk hd))
  apply TypedPure.ex
  apply TypedPure.both (.mem .top (.wk (.wk hd)))
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    (.mem .top (.wk (.wk .top)))

theorem strongFormula {r : X → X → Prop} (B : Base r) : TypedPure r id (StrongAt B) := by
  unfold StrongAt
  apply TypedPure.both
  · unfold Limit
    apply TypedPure.both (Base.ordinalPure .root)
    unfold EmptyAt
    scope_pure
  have h (a : X) : (∀ x, r x (B.stage a) → Collapse.RegularOn r x a) ↔
      ∀ u, B.stage a = u → ∀ x, r x u → Collapse.RegularOn r x a :=
    ⟨fun h _ e => e ▸ h,fun h => h _ rfl⟩
  simp only [h]
  apply TypedPure.all
  apply TypedPure.imp (B.stageDef (.wk .root) .top)
  apply TypedPure.all
  exact .imp (.mem .top (.wk .top)) (regularFormula .top (.wk (.wk .root)))

namespace Orbit
variable {w : World M X} {k : w.NumberOps} {d i j : M} (O : Orbit w k d)

theorem strong (h : le i d) : StrongAt O.D.base (O.point i) := by
  refine O.induct (strongFormula O.D.base) ⟨O.first.limit,O.first.strong⟩ ?_ h
  intro n hn old
  rw [← O.shifted hn]
  let a := O.atLevel n (le_of_lt hn)
  exact ⟨O.E.carriesLimit a old.1,O.E.carriesStrong a old.1.1 (O.below (le_of_lt hn)) old.2⟩

theorem grows (h : lt i d) : w.mem (O.point i) (O.point (S i)) := by
  let Q := fun x => ∃ y, Reads w.mem O.f x y ∧ w.mem x y
  have q : TypedPure w.mem id Q :=
    .ex (.both (TypedPure.reads (.param _) (.wk .root) .top) (.mem (.wk .root) .top))
  have b : Q O.start.val := ⟨_,O.E.graph O.start,O.first.above⟩
  have s (n : M) (m : lt n d) (old : Q (O.point n)) : Q (O.point (S n)) := by
    obtain ⟨z,r,t⟩ := old
    rw [Collapse.single O.E.maps r (O.step n m)] at t
    let a := O.atLevel n (le_of_lt m)
    let c := O.atLevel (S n) (succ_le_of_lt m)
    refine ⟨_,O.E.graph c,?_⟩
    have u : w.mem (O.E.move a).val (O.E.move c).val := (O.E.map.edge a c).mp t
    rwa [O.shifted m] at u
  obtain ⟨y,e,p⟩ := O.induct q b s (le_of_lt h)
  exact Collapse.single O.E.maps e (O.step i h) ▸ p

theorem ascending (l : lt i j) (h : le j d) : w.mem (O.point i) (O.point j) := by
  let T := fun u => ∃ x, Reads w.mem O.u u x ∧ w.mem (O.point i) x
  have pure : TypedPure w.mem id T :=
    .ex (.both (TypedPure.reads (.param _) (.wk .root) .top) (.mem (.param _) .top))
  obtain ⟨a,g⟩ := O.D.base.sep _ pure (k.number (S d))
  have copy := w.numberCopy k (TOP3.Critical.adjoin O.D.base.rows)
  have test (n : M) (m : le n d) :
      w.mem (k.number n) a ↔ w.mem (O.point i) (O.point n) := by
    rw [g]
    constructor
    · rintro ⟨_,x,r,t⟩
      exact Collapse.single O.run r (O.value n m) ▸ t
    exact fun t => ⟨(copy.order ..).mpr (lt_succ.mpr m),_,O.value n m,t⟩
  let P := fun n => lt i n → le n d → w.mem (k.number n) a
  have p : Definable P := by
    have t := k.containsDef a
    unfold P Definable
    apply dp_imp (dp_lt (dt_const i) (dt_var 0))
    apply dp_imp
    · unfold le S
      definable
    exact t
  apply (test j h).mp
  suffices P j from this l h
  apply induction_on j p (fun t => (not_lt_zero i t).elim)
  intro n ih k' m
  have v := lt_of_lt_of_le (lt_succ_self n) m
  have s := O.grows v
  apply (test _ m).mpr
  rcases lt_succ.mp k' with u|rfl
  · have x := (test n (le_of_lt v)).mp (ih u (le_of_lt v))
    exact (O.strong m).1.1.1 _ s _ x
  exact s

theorem large (h : le i d) : w.mem O.D.omega (O.point i) := by
  have b := O.first.large
  rw [← O.beginAt] at b
  rcases zero_le i with l|e
  · exact (O.strong h).1.1.1 _ (O.ascending l h) _ b
  exact e ▸ b

#print axioms strong
#print axioms ascending
end Orbit
end LTF.CHOICE
