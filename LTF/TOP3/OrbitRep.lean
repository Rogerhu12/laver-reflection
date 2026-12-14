import LTF.TOP3.OrbitActive

/-! Arithmetic descriptions of the two quantifications used by commands.
In a rejection at rank r+1 the last coordinate may increase. The opposed
test sees only ranks through r, so this does not change its value. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l r i j x y u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {U V : M → Prop} {A B : Prefix P r}

def Denied (L : Series T h H l) (P : Slots T h M) (r : M) (u : M → Prop) (a : M) :=
  ∀ b, Reach L P r a b → ¬ u b

def Switch (L : Series T h H l) (e : Edit P) (r z a b : M) :=
  ∃ i j x y, a = addr i j x ∧ b = addr i j y ∧ Active L P r i j y ∧ e.alter z x y

def Projected (L : Series T h H l) (e : Edit P) (r z : M) (u : M → Prop) (a : M) :=
  ∃ b, Switch L e r z a b ∧ u b

theorem Rep.deny (d : Rep L A U) (hr : le (S r) H) :
    Rep L A.deny (Denied L P (S r) U) := by
  intro i j x f
  have l := le_of_lt (lt_succ_self r)
  constructor
  · intro no p hp m yes
    obtain ⟨q,act⟩ := compose T p j
    have k := f.move hr hp m act
    refine no (addr i q (P.push p x)) ⟨i,j,x,i,q,_,rfl,rfl,f,k,p,hp,rfl,
      fun _ _ => (act.action _).symm,.inr (act.action _).symm⟩ ?_
    apply (d (k.cut hr l)).mpr
    rw [act.image_eq]
    exact yes
  · rintro no _ ⟨k,q,y,m,p,z,e,rfl,_,g,w,hq,rfl,eq,b⟩ hit
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj e
    have sm := lt_of_le_of_lt b (g.front hr).top
    apply no w hq sm
    exact A.congr ((g.front hr).cut l) (((f.front hr).map sm).cut l) g.2.2.2
      (fun k hk => (eq k (lt_succ.mpr hk)).symm) ((d (g.cut hr l)).mp hit)

theorem Rep.project (d : Rep L A U) (e : Edit P) (z : M) :
    Rep L (e.counter z A) (Projected L e r z U) := by
  intro i j x f
  constructor
  · rintro ⟨_,⟨k,q,y,w,a,rfl,g,eq⟩,hit⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj a
    exact ⟨_,g.2.2.2,eq,(d g).mp hit⟩
  · rintro ⟨y,ok,alt,hit⟩
    have g : Active L P r i j y := ⟨f.1,f.2.1,f.2.2.1,ok⟩
    exact ⟨_,⟨_,_,_,_,rfl,rfl,g,alt⟩,(d g).mpr hit⟩

theorem Rep.both (a : Rep L A U) (b : Rep L B V) :
    Rep L (A.both B) (fun z => U z ∧ V z) := by
  intro i j x f
  exact and_congr (a f) (b f)

theorem Rep.weaken (a : Rep L A U) (k : le r v) (b : le v H) : Rep L (A.weaken k) U := by
  intro i j x f
  exact a (f.cut b k)

theorem Rep.change (a : Rep L A U) (eq : ∀ z, Admits L P r z → (V z ↔ U z)) :
    Rep L A V := by
  intro i j x f
  exact (eq _ ⟨_,_,_,rfl,f⟩).trans (a f)

theorem Rep.test (a : Rep L A U) (hr : le r H) (w : Point L P)
    (row : Row T h j) (src : w.col = image T j (L.col w.time)) :
    U (addr w.time j w.arg) ↔ A.test L hr w := by
  have f := w.front.cut hr
  have ok := w.valid
  rw [src] at f ok
  change _ ↔ A.holds w.arg w.col
  rw [src]
  exact a ⟨w.bound,row,f.top,ok⟩

private theorem test_ext (X Y : Test (Point.frame L P)) (h : X.holds = Y.holds) :
    X = Y := by
  cases X
  cases Y
  simp only [Test.mk.injEq]
  exact h

theorem Rep.test_eq {B : Prefix P u} (a : Rep L A U) (b : Rep L B U)
    (hr : le r H) (hu : le u H) : A.test L hr = B.test L hu := by
  have same : (A.test L hr).holds = (B.test L hu).holds := by
    funext w
    obtain ⟨j,row,src⟩ := w.src
    exact propext ((a.test hr w row src).symm.trans (b.test hu w row src))
  exact test_ext _ _ same

#print axioms Rep.deny
#print axioms Rep.test_eq
end LTF.TOP3.Command
