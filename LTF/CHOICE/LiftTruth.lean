import LTF.CHOICE.LiftSchedule

/-! Lifting by names. A formula may express satisfaction of a coded
formula at a coded assignment. The argument works directly for any
common code type and does not recurse on external syntax. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}

variable {F N N' U W : Type} {π : Projection A B} {j : X → Y}
  {H : X → Prop} {G : Y → Prop} {q : Y}

structure Language (F : Type) where
  equal : F
  neg : F → F

/-- Both name interpretations and the lifted map are relations. A
point can have many names and no choice of representatives is made. -/
structure Reading (L : Language F) (H : X → Prop) (N U : Type) where
  value : N → U → Prop
  total : ∀ n, ∃ x, value n x
  named : ∀ x, ∃ n, value n x
  forces : X → F → N → N → Prop
  sat : F → U → U → Prop
  equal : ∀ x y, sat L.equal x y ↔ x = y
  neg : ∀ e x y, sat (L.neg e) x y ↔ ¬ sat e x y
  truth : ∀ {n m x y}, value n x → value m y → ∀ e, sat e x y ↔
    ∃ p, H p ∧ forces p e n m

variable {L : Language F} {R : Reading L H N U} {S : Reading L G N' W}

/-- Transfer of forcing is required only in the forward direction.
Applying it to the negative formula gives reflection. -/
structure Transport (R : Reading L H N U) (S : Reading L G N' W) (j : X → Y)
    (names : N → N' → Prop) : Prop where
  total : ∀ n, ∃ m, names n m
  incl : ∀ p, H p → G (j p)
  force : ∀ {n n' m m'}, names n n' → names m m' →
    ∀ p e, R.forces p e n m → S.forces (j p) e n' m'

def linked (R : Reading L H N U) (S : Reading L G N' W) (names : N → N' → Prop)
    (x : U) (y : W) :=
  ∃ n m, R.value n x ∧ names n m ∧ S.value m y

variable {names : N → N' → Prop} {x x' : U} {y y' : W}

theorem transportOfAligned (a : Aligned π j q) (h : Saturated B G) (member : G q)
    {R : Reading L (π.project G) N U}
    (t : ∀ n, ∃ m, names n m)
    (f : ∀ {n n' m m'}, names n n' → names m m' →
      ∀ p e, R.forces p e n m → S.forces (j p) e n' m') :
    Transport R S j names :=
  ⟨t,fun _ e => a.includes h member e,f⟩

namespace Transport
variable (a : Transport R S j names)
include a

theorem existsImage (x : U) : ∃ y, linked R S names x y := by
  obtain ⟨n,b⟩ := R.named x
  obtain ⟨m,c⟩ := a.total n
  obtain ⟨y,d⟩ := S.total m
  exact ⟨y,n,m,b,c,d⟩

theorem forward (l : linked R S names x y) (r : linked R S names x' y')
    (e : F) (t : R.sat e x x') : S.sat e y y' := by
  obtain ⟨n,n',u,i,v⟩ := l
  obtain ⟨m,m',u',k,v'⟩ := r
  obtain ⟨p,h,f⟩ := (R.truth u u' e).mp t
  exact (S.truth v v' e).mpr ⟨j p,a.incl p h,a.force i k p e f⟩

theorem transfer (l : linked R S names x y) (r : linked R S names x' y')
    (e : F) : R.sat e x x' ↔ S.sat e y y' := by
  refine ⟨a.forward l r e,?_⟩
  intro t
  apply Classical.byContradiction
  exact fun f => (S.neg e _ _).mp (a.forward l r _ ((R.neg e _ _).mpr f)) t

theorem equality (l : linked R S names x y) (r : linked R S names x' y') :
    x = x' ↔ y = y' :=
  (R.equal x x').symm.trans ((a.transfer l r L.equal).trans (S.equal y y'))

theorem single (l : linked R S names x y) (r : linked R S names x y') :
    y = y' := (a.equality l r).mp rfl

theorem injective (l : linked R S names x y) (r : linked R S names x' y) :
    x = x' := (a.equality l r).mpr rfl

theorem restrict {P : U → Prop} {Q : W → Prop}
    (stable : ∀ x y, linked R S names x y → P x → Q y) (x : U) (p : P x) :
    ∃ y, Q y ∧ linked R S names x y ∧ ∀ z, linked R S names x z → y = z := by
  obtain ⟨y,t⟩ := a.existsImage x
  exact ⟨y,stable x y t p,t,fun _ h => a.single t h⟩

end Transport
#print axioms transportOfAligned
#print axioms Transport.transfer
#print axioms Transport.single
end LTF.CHOICE.Lift
