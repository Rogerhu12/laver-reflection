import LTF.TOP3.Relative

/-! The mixed graph on one slot space.  A graph translated by j
acts on every argument admitted at j(d), including arguments
outside the original image. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table val2 val2_spec val2_bound)
open LTF.E.Coded.PAQuery.Table (Tail tail_lt tail_exists tail_bound)
variable {M : Type} [Ops M] [IsPA M] {s t h u v r d j k a b c p q x y z : M}
  {T : Table s t}
variable {P : Slots T h M} {f : M}

/-- Two decompositions of the same operation on table entries
produce the same action on the slots at their common live input. -/
theorem Relative.Local.square (L : Relative.Local P) (o : P.ok u x)
    (r : Row T h p) (w : Row T h q) (f : Row T h j) (g : Row T h k)
    (law : ∀ z, T.star p (T.star q z) = T.star j (T.star k z))
    (sm : lt (T.action p (T.action q u)) s) :
    P.push p (P.push q x) = P.push j (P.push k x) := by
  obtain ⟨a,m⟩ := compose T p q
  obtain ⟨b,n⟩ := compose T j k
  have eq : Through T u a b :=
    Through.equal (fun z => by rw [m.law,n.law,law]) u
  have a₀ : lt (T.action a u) s := by rw [m.action]; exact sm
  have b₀ : lt (T.action b u) s := by rw [← eq.top]; exact a₀
  rw [P.mul o r w m a₀,P.mul o f g n b₀]
  exact L.congr o (m.row r w) (n.row f g) a₀ eq

namespace Moving

/-- f is the original row. j moves both the domain and the graph.
The output coordinate is exactly j(f(d)). -/
def Link (P : Slots T h M) (d f j x y : M) :=
  P.ok (T.action j d) x ∧ P.push (T.star j f) x = y

theorem valid (w : Row T h f) (base : le h s)
    (sm : lt (T.action j (T.action f d)) s) (l : Link P d f j x y) :
    P.ok (T.action j (T.action f d)) y := by
  rw [← T.act_intertwine] at sm ⊢
  rw [← l.2]
  exact P.valid l.1 (w.lift base j) sm

theorem congr (L : Relative.Local P) (w : Row T h f) (base : le h s)
    (dl : le d u) (fl : le (T.action f d) u) (e : Through T u j k)
    (sm : lt (T.action j u) s) (l : Link P d f j x y) : Link P d f k x y := by
  have live : lt (T.action (T.star j f) (T.action j d)) s := by
    rw [T.act_intertwine]
    exact lt_of_le_of_lt (T.act_mono fl) sm
  exact ⟨by rw [← e.atCoord _ dl]; exact l.1,
    (L.congr l.1 (w.lift base j) (w.lift base k) live (e.lift dl fl)).symm.trans l.2⟩

theorem move (L : Relative.Local P) (w : Row T h f) (base : le h s)
    (r : Row T h q) (c : Compose T q j k)
    (ad : lt (T.action k d) s) (af : lt (T.action k (T.action f d)) s)
    (l : Link P d f j x y) : Link P d f k (P.push q x) (P.push q y) := by
  rw [c.action] at ad af
  refine ⟨by rw [c.action]; exact P.valid l.1 r ad,?_⟩
  rw [← l.2]
  symm
  apply L.square l.1 r (w.lift base j) (w.lift base k) r
  · intro z
    rw [T.ld,c.law]
  rw [T.act_intertwine]
  exact af

theorem atZero (o : P.ok d x) (r : Row T h f) (b : le d s) :
    Link P d f (num 0) x (P.push f x) := by
  unfold Link
  rw [T.atZero b,T.unit r.small]
  exact ⟨o,rfl⟩

theorem linkDef (p : Env.Finite P b) (d f : M) :
    Definable₄ (fun j x y (_ : M) => Row T h j ∧ Link P d f j x y) := by
  have eq (j x y : M) : Row T h j ∧ Link P d f j x y ↔
      Row T h j ∧ ∃ u a, ActionAt T j d u ∧ StarAt T j f a ∧
        P.ok u x ∧ P.push a x = y := by
    constructor
    · rintro ⟨r,o,e⟩
      exact ⟨r,_,_,⟨r.small,rfl⟩,⟨r.small,rfl⟩,o,e⟩
    rintro ⟨r,_,_,⟨_,rfl⟩,⟨_,rfl⟩,o,e⟩
    exact ⟨r,o,e⟩
  unfold Definable₄
  simp only [eq]
  repeat' first
    | apply dpRow
    | apply dpActionAt
    | apply dpStarAt
    | apply app₂ p.dom
    | apply p.dpPush
    | apply dp_and
    | apply dp_ex
    | apply dt_var
    | apply dt_const

end Moving
#print axioms Moving.move
#print axioms Moving.linkDef
end LTF.TOP3.Command
