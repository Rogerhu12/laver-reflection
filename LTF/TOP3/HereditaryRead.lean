import LTF.TOP3.HereditaryScreen

/-! Both directions of the rank change at a later column. The
assignment can use labels from the entire mixed domain. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {H l X n a r R f e m : M} {F G : M → M} {p : Env.Finite P b}

variable {g : Env.Finite P b} {A : Prefix (Env.slots g m) r}

def chooseRow (g : Env.Finite P b) (raw : M → M → M → Prop)
    (A : Prefix (Env.slots g m) r) (F : M → M) (H a n e j x : M) :=
  sectionRow P raw (F (num 0)) a j x ∧ Relative.update g A F H n e j x

theorem earlierRead (w : Rows P raw) (o : P.ok (F (num 0)) a)
    (L : Edge T h H (image T j F) G) (hr : le r H)
    (good : Env.Good P m b (G (num 0)) f)
    (off : Env.Off m b n ((Env.slots g m).push j e) f) (atX : Env.At m b f n x)
    (read : chooseRow g raw A F H a n e j x) :
    raw (G (num 0)) x (P.push j a) ∧ A.holds f G := by
  have low := L.before (zero_le _) (zero_le _)
  exact ⟨w.up (P.valid o read.1.1 read.1.2.1) (le_of_lt low) (L.dst.bound (zero_le _))
    read.1.2.2,Relative.readUpdate L hr good off atX read.2⟩

theorem laterRead (z : Inherited P raw) (o : P.ok (F (num 0)) a)
    (L : Relative.Return T h H R j q k F G) (hr : le r R) (high : le R H)
    (old : (Env.slots g m).ok (F (num 0)) e)
    (good : Env.Good P m b (G (num 0)) f)
    (off : Env.Off m b n ((Env.slots g m).push j e) f) (atX : Env.At m b f n x)
    (hit : raw (G (num 0)) x (P.push j a)) (yes : A.holds f G) :
    P.push q x = x ∧ chooseRow g raw A F H a n e k x := by
  have v := P.valid o L.prior (L.edge.src.bound (zero_le _))
  have low := L.edge.before (zero_le _) (zero_le _)
  have small := L.edge.dst.bound (zero_le _)
  have fixed := z v (P.extend v (le_of_lt low) small) hit L.witness.row
  refine ⟨fixed,⟨L.comp.row L.row L.prior,?_,?_⟩,L.updated high hr old good off atX yes⟩
  · change lt (image T k F (num 0)) s
    rw [L.agree _ (zero_le _)]
    exact small
  · change raw (image T k F (num 0)) x (P.push k a)
    rw [L.agree _ (zero_le _),L.earlier o]
    exact hit

#print axioms laterRead
end LTF.TOP3.Command.Heredity
