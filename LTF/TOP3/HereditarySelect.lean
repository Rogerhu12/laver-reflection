import LTF.TOP3.HereditaryRead

/-! The resulting name lives in the source domain, even when the
set being separated and the parameters are all in the added layer.
Membership in the conclusion is the unsaturated raw relation. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {H l X n a r R f e m : M} {F G : M → M} {p : Env.Finite P b}

variable {g : Env.Finite P b} {A : Prefix (Env.slots g m) r}

def Reply (P : Slots T h M) (raw : M → M → M → Prop) (G : M → M) (x y : M) :=
  ∃ q, Row T h q ∧ lt (T.action q (G (num 2))) s ∧
    raw (T.action q (G (num 0))) (P.push q x) (P.push q y)

def Select (g : Env.Finite P b) (raw : M → M → M → Prop)
    (A : Prefix (Env.slots g m) r) (F : M → M) (H a n e y : M) :=
  P.ok (S (F H)) y ∧
  ∀ (j : M) (G : M → M), Row T h j → Edge T h H (image T j F) G →
    P.ok (G (num 0)) (P.push j y) ∧
    ∀ f x, Env.Good P m b (G (num 0)) f →
      Env.Off m b n ((Env.slots g m).push j e) f → Env.At m b f n x →
      (raw (G (num 0)) x (P.push j y) → raw (G (num 0)) x (P.push j a) ∧ A.holds f G) ∧
      (raw (G (num 0)) x (P.push j a) → A.holds f G → Reply P raw G x (P.push j y))

variable {B : Prefix (Env.slots (finite p d) m) r}

theorem chooseFamily (w : Rows P raw) (z : Relative.Local P)
    (f : Front s h H F) (o : (layer p d).ok (F (num 0)) a)
    (orig : (Env.slots (finite p d) m).ok (F (num 0)) e)
    (t : Relative.Family (Env.slots (finite p d) m) (F H) (Relative.slice B F H))
    (n : M) :
    Relative.Family P (F H) (chooseRow (finite p d) (members p raw) B F H a n e) := by
  have loc := localLayer p d z
  have j := Relative.updateFamily loc f orig t n
  exact lower p w f o (restrict (finite p d) (rows p d w) loc f o j)

theorem selectedReply (w : Rows P raw) (z : Inherited P raw)
    (o : (layer p d).ok (F (num 0)) a)
    (orig : (Env.slots (finite p d) m).ok (F (num 0)) e)
    (jrow : Row T h j) (L : Edge T h H (image T j F) G)
    (hi : lt R H) (mark : le (num 2) R) (hr : le r R)
    (g : Relative.Family P (F H) (chooseRow (finite p d) (members p raw) B F H a n e))
    (c : Relative.Code s b (F H) y (chooseRow (finite p d) (members p raw) B F H a n e))
    (valf : Env.Good (layer p d) m (after s b) (G (num 0)) f)
    (off : Env.Off m (after s b) n ((Env.slots (finite p d) m).push j e) f)
    (atX : Env.At m (after s b) f n x)
    (hit : members p raw (G (num 0)) x ((layer p d).push j a)) (yes : B.holds f G) :
    Reply (layer p d) (members p raw) G x ((layer p d).push j (add b y)) := by
  obtain ⟨q,k,u⟩ := Relative.returning jrow L hi
  obtain ⟨fix,read⟩ := laterRead (inherited p w d z) o u hr (le_of_lt hi)
    orig valf off atX hit yes
  have sm := lt_of_le_of_lt (T.act_mono (L.dst.mono mark (le_of_lt hi))) u.low
  refine ⟨q,u.row,sm,?_⟩
  rw [fix]
  change members p raw _ x (push p q (push p j (add b y)))
  rw [pushNew,pushNew,membersNew]
  exact (g.visit p c u (le_of_lt hi)).mpr read

#print axioms selectedReply
end LTF.TOP3.Command.Heredity
