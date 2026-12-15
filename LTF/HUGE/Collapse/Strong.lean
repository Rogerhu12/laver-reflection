import LTF.HUGE.Collapse.Regular

/-! To pull an injection into a powerset down to a trace, keep a
coordinate that distinguishes each pair of unequal images. This uses
normality twice, not an intersection indexed by all pairs. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {g P : X}

def Pull (r : X → X → Prop) (g d y u : X) :=
  ∀ i, r i u ↔ r i d ∧ ∃ j, Reads r g i j ∧ r j y

theorem pullDef : D2 r (Pull r g d) := by
  intro Γ sc y u h l
  unfold Pull
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk l))
  apply TypedPure.both (.mem .top (par d))
  apply TypedPure.ex
  exact .both (.reads (par g) (.wk .top) .top) (.mem .top (.wk (.wk h)))

theorem Pull.test (p : Pull r g d y u) (m : FunctionalOn r (Reads r g) d)
    (l : r i d) (e : Reads r g i j) : r i u ↔ r j y := by
  constructor
  · intro h
    obtain ⟨z,w,b⟩ := ((p i).mp h).2
    obtain ⟨_,_,uniq⟩ := m i l
    have eq := (uniq _ w).trans (uniq _ e).symm
    exact eq ▸ b
  exact fun h => (p i).mpr ⟨l,j,e,h⟩

theorem Strong.pigeon (p : Strong r a) (Z : Kit r) (l : r d a)
    (m : FunctionalOn r (Reads r g) d) {R : X → X → Prop} (q : D2 r R)
    (all : ∀ i, r i a → ∃ y, R i y)
    (dist : ∀ i, r i a → ∀ j, r j a → ∀ y z, R i y → R j z →
      (∀ h, r h d → ∀ u, Reads r g h u → (r u y ↔ r u z)) → i = j) : False := by
  obtain ⟨B,b⟩ := Z.power d
  let F := fun i u => ∃ y, R i y ∧ Pull r g d y u
  have pureF : D2 r F := by
    intro Γ sc i u h s
    unfold F
    apply TypedPure.ex
    exact .both (q (.wk h) .top) (pullDef .top (.wk s))
  have total : ∀ i, r i a → ∃ u, r u B ∧ F i u := by
    intro i h
    obtain ⟨y,e⟩ := all i h
    let V := fun z => ∃ j, Reads r g z j ∧ r j y
    have pureV : D1 r V := by
      intro Γ sc z w
      unfold V
      apply TypedPure.ex
      exact .both (.reads (par g) (.wk w) .top) (.mem .top (par y))
    obtain ⟨u,n⟩ := Z.cut d pureV
    exact ⟨u,(b u).mpr (fun z w => ((n z).mp w).1),y,e,n⟩
  obtain ⟨f,mf,law⟩ := Z.select a B pureF total
  refine p d l B (fun x => (b x).mp) ⟨f,mf,?_⟩
  intro i j v h e
  obtain ⟨y,u,s⟩ := law i v h
  obtain ⟨z,w,t⟩ := law j v e
  exact dist i (key mf h) j (key mf e) y z u w
    (fun _ n _ c => (s.test m n c).symm.trans (t.test m n c))

def Separates (r : X → X → Prop) (f i j y : X) :=
  ∃ u v, Reads r f i u ∧ Reads r f j v ∧ ¬ (r y u ↔ r y v)

theorem sepDef : D3 r (Separates r f) := by
  intro Γ sc i j y h l m
  unfold Separates
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.reads (par f) (.wk (.wk h)) (.wk .top))
    (.both (.reads (par f) (.wk (.wk l)) .top)
      (.neg (.iff' (.mem (.wk (.wk m)) (.wk .top)) (.mem (.wk (.wk m)) .top))))

theorem Curve.noInjection (C : Curve r x b a g) (Z : Kit r) (p : Strong r a)
    (l : r c x) (n : r c b) (s : Sub r b t) (bound : ∀ y, r y P → Sub r y c)
    (m : MapsTo r f b P) (inj : Injects r f)
    (test : ∀ i, r i x → ∀ j, r j x →
      (∃ y, r y t ∧ Separates r f i j y) → ∃ y, r y x ∧ Separates r f i j y) : False := by
  obtain ⟨d,u,v⟩ := C.onto c l n
  have D := C.lower u v
  let R := fun i y => ∃ j, Reads r g i j ∧ Reads r f j y
  have q : D2 r R := by
    intro Γ sc i y w h
    unfold R
    apply TypedPure.ex
    exact .both (.reads (par g) (.wk w) .top) (.reads (par f) .top (.wk h))
  apply p.pigeon Z u D.total q
  · intro i h
    obtain ⟨j,rj,_⟩ := C.total i h
    obtain ⟨y,ry,_⟩ := read m (C.out i h _ rj).2
    exact ⟨y,j,rj,ry⟩
  rintro i hi j hj y z ⟨i',gi,fy⟩ ⟨j',gj,fz⟩ h
  have ix := (C.out i hi _ gi).1
  have jx := (C.out j hj _ gj).1
  have cy := bound y (value m fy)
  have cz := bound z (value m fz)
  have eq : y = z := by
    apply Z.ext
    intro w
    apply Classical.byContradiction
    intro diff
    have member {y z w : X} (u : Sub r y c) (v : Sub r z c)
        (h : ¬ (r w y ↔ r w z)) : r w c := by
      apply Classical.byContradiction
      intro no
      exact h ⟨fun m => False.elim (no (u _ m)),fun m => False.elim (no (v _ m))⟩
    obtain ⟨w',wx,y',z',e₁,e₂,ne⟩ := test i' ix j' jx
      ⟨w,s _ (C.cod.1 c n _ (member cy cz diff)),y,z,fy,fz,diff⟩
    have ey := unique m e₁ fy
    have ez := unique m e₂ fz
    subst y' z'
    obtain ⟨h',hl,hg⟩ := D.onto w' wx (member cy cz ne)
    exact ne (h h' hl w' hg)
  subst z
  have ij := inj i' j' y fy fz
  subst j'
  rcases C.dom.2.2 i j hi hj with e|e|e
  · exact e
  · exact False.elim (Z.ir i' ((C.ord i hi j hj i' i' gi gj).mp e))
  exact False.elim (Z.ir i' ((C.ord j hj i hi i' i' gj gi).mp e))

theorem Seed.goodStep (S : Seed r I U k t) (p : Good r a)
    (u : Ordinal r a) (v : Ordinal r b) (s : Sub r b t)
    (tr : Large r U (fun x => TraceType r x b a)) : Good r b := by
  refine ⟨S.regularStep p.1 u v s tr,?_⟩
  rintro c l P bound ⟨f,m,j⟩
  obtain ⟨x,_,⟨d,e⟩,test⟩ :=
    ((tr.both (S.point (s c l)) S.F).both (S.pick₂ (sepDef (f := f))) S.F).witness S.F
  obtain ⟨g,C⟩ := curve u v d
  exact C.noInjection S.Z p.2 e l s bound m j test

#print axioms Strong.pigeon
#print axioms Seed.goodStep
end LTF.HUGE.Standard.Collapse
