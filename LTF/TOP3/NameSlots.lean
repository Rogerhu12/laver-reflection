import LTF.TOP3.NamePush

/-! T3-R. A bounded slot system of actual H6 names on the
checked action. The hypothesis on h makes block zero fixed. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}
variable {R U V : M → M → Prop}

open LTF.E.Coded.PAQuery (Act Table)
variable [IsPA M] {T : Table s t} {p q : M}

def Ok (s u x : M) := lt u s ∧ Depth u u x

private theorem extend (o : Ok s u x) (m : le u v) (l : lt v s) : Ok s v x :=
  ⟨l,o.2.mono m m⟩

theorem action (l : lt (num 0) h) (o : Ok s u x) (r : Row T h j)
    (m : lt (T.action j u) s) :
    Move (Act s t j) x (push s t j x) ∧ Ok s (T.action j u) (push s t j x) := by
  have a := faithful l (lt_of_le_of_lt (zero_le _) o.1) r
  have b := T.act_ge (le_of_lt o.1) j
  have f : ∀ i, lt i u → ∃ k, Act s t j i k ∧ lt k (T.action j u) := by
    intro i p
    have t := lt_of_le_of_lt (T.act_mono (le_of_lt p)) m
    exact ⟨_,(T.graph r.small _ _).mpr ⟨lt_trans p o.1,t,rfl⟩,T.act_strict t p⟩
  obtain ⟨y,g,e⟩ := moveTotal a b f o.2
  rw [push_eq g]
  exact ⟨g,m,e.mono (le_refl _) b⟩

theorem fixed (o : Ok s u x) (r : Row T u j) : push s t j x = x := by
  apply push_eq
  refine moveFixed (defAct ..) ?_ o.2
  intro i p
  have b := lt_trans p o.1
  exact (T.graph r.small _ _).mpr ⟨b,b,r.fix _ p⟩

private theorem composeAt (l : lt (num 0) h) (o : Ok s u x) (p₀ : Row T h p)
    (q₀ : Row T h q) (g : Compose T p q j) (m : lt (T.action j u) s) :
    push s t p (push s t q x) = push s t j x := by
  have pb : lt (T.action p (T.action q u)) s := by rw [← g.action]; exact m
  have qb := lt_of_le_of_lt (T.act_ge (T.action_bound q u) p) pb
  obtain ⟨a,b⟩ := action l o q₀ qb
  have c := (action l b p₀ pb).1
  exact (push_eq (a.comp c (actComp p₀ q₀ g))).symm

noncomputable def slots (T : Table s t) (l : lt (num 0) h) : Slots T h M where
  ok := Ok s
  push := push s t
  extend := extend
  valid := fun o r m => (action l o r m).2
  unit := fun o => fixed o (Row.zero T (le_of_lt o.1))
  mul := composeAt l
  fixed := fixed

theorem okDef (T : Table s t) (l : lt (num 0) h) : Definable₂ (slots T l).ok := by
  change Definable₂ (Ok s)
  have d : Definable₂ (fun u x : M => Depth u u x) := by
    have df := fitsDef (M := M)
    have dn := dpNormal (M := M)
    have db : Definable₂ (bit (M := M)) := by
      unfold Definable₂ bit pair S
      definable
    unfold Definable₂ Depth Closed Shape mark ord bag pair S
    definable
  exact dp_and (dp_lt (dt_var 0) (dt_const _)) d

theorem bound (T : Table s t) (l : lt (num 0) h) :
    ∃ b, ∀ {u x}, (slots T l).ok u x → lt x b := by
  obtain ⟨b,p⟩ := depthBound s s
  refine ⟨b,?_⟩
  intro u x o
  change Ok s u x at o
  exact p _ (o.2.mono (le_of_lt o.1) (le_of_lt o.1))

theorem slotsDef (T : Table s t) (l : lt (num 0) h) :
    Definable₄ (fun j x y (_ : M) => (slots T l).push j x = y) := pushDef s t

theorem respects (l : lt (num 0) h) (a : Ok s u x) (b : Ok s u y)
    (r : Row T h j) (m : lt (T.action j u) s) :
    (x = y ↔ push s t j x = push s t j y) ∧ (mem x y ↔ mem (push s t j x) (push s t j y)) := by
  have p := (action l a r m).1
  have q := (action l b r m).1
  have f := faithful l (lt_of_le_of_lt (zero_le _) a.1) r
  exact ⟨moveEq f p q,moveMem f (actOrder T r.small) p q⟩

#print axioms slots
#print axioms respects
end LTF.TOP3.Command.Names
