import LTF.TOP3.RelativeStore
import LTF.TOP3.NameRaw
import LTF.TOP3.NameWorld

/-! Separation across one extra layer. The index of the free variable,
the parameter assignment and the old set are fixed before reading
the formula. In particular the stack of PA labels is not chosen
anew for each member. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d X a b i j k q r x y n v c : M}
  {T : Table s t} {p : lt (num 0) h} {L : Series T h H l}
  {F G : M → M} {A : Prefix (domain T p d) r}

def filtered (A : Prefix (domain T p d) r) (F : M → M) (H a n b j x : M) :=
  raw T h (F (num 0)) a j x ∧ Relative.update (finite T p) A F H n b j x

theorem filterFamily (w : World L p d) (o : Ok s (w.col (num 0)) a)
    (u : Relative.Family (domain T p d) (w.col H) (Relative.slice A w.col H)) (n : M) :
    Relative.Family (slots T p) (w.col H) (filtered A w.col H a n w.arg) := by
  have low := w.front.mono (zero_le _) (le_refl _)
  have t := Relative.updateFamily (localSlots T p) w.front w.valid u n
  apply t.screen _ (rawDef T h _ _)
  · intro j k x _ row agree z
    exact rawCongr p o row (fun i hi => agree _ (le_trans hi low)) z
  · intro j q k x row z sm test
    exact rawPositive p o test row (lt_of_le_of_lt (T.act_mono low) sm) z

theorem filterRead (w z : World L p d) (e : Edge T h H (image T j w.col) z.col)
    (hr : le r H) (o : Env.Off d (cap T p) n ((domain T p d).push j w.arg) z.arg)
    (m : Load z n x) (f : filtered A w.col H a n w.arg j x) :
    H6.Names.mem x ((slots T p).push j a) ∧ A.holds z.arg z.col :=
  ⟨f.1.2.2,Relative.readUpdate e hr (proper z) o m f.2⟩

theorem filterReturn (w z : World L p d) (aok : Ok s (w.col (num 0)) a)
    (u : Relative.Return T h H d j q k w.col z.col) (hd : le d H) (hr : le r d)
    (o : Env.Off d (cap T p) n ((domain T p d).push j w.arg) z.arg)
    (m : Load z n x) (test : H6.Names.mem x ((slots T p).push j a))
    (yes : A.holds z.arg z.col) :
    (slots T p).push q x = x ∧ filtered A w.col H a n w.arg k x := by
  have f : raw T h (w.col (num 0)) a j x :=
    ⟨u.prior,u.edge.src.bound (zero_le _),test⟩
  have fix := rawFixed p aok f u.witness.row
  have sm : lt (T.action k (w.col (num 0))) s := by
    change lt (image T k w.col (num 0)) s
    rw [u.agree _ (zero_le _)]
    exact z.front.bound (zero_le _)
  have g := rawPositive p aok f u.row sm u.comp
  rw [fix] at g
  exact ⟨fix,g,u.updated hd hr w.valid (proper z) o m yes⟩

#print axioms filterFamily
#print axioms filterReturn
end LTF.TOP3.Command.Names
