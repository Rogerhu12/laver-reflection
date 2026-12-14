import LTF.TOP3.ActivationChain
import LTF.TOP3.SeparationName

/-! The row extracted from the truth table has entries of bounded
grade, even above a moved support. The same universe can therefore
supply the witness. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}
variable {w u z : Point L (Env.slots p d)}

variable {rank : M → M}

variable {F G : M → M} {A : Prefix (Env.slots p d) r} {e R : M}

theorem Activated.capture (g : Activated P raw rank s) (f : Front s h H F)
    (o : P.ok (F (num 0)) a)
    (orig : (Env.slots p d).ok (F (num 0)) e)
    (t : Relative.Family (Env.slots p d) (F H) (Relative.slice A F H))
    (last : lt (S (F H)) s) (n : M) :
    ∃ y, Delivered P raw (F H) (chooseRow p raw A F H a n e) y := by
  have low := f.mono (zero_le _) (le_refl _)
  have z := Relative.updateFamily g.localAct f orig t n
  apply g.cover (F H) f.top (le_trans f.start low) last _
    (restrict p g.rows g.localAct f o z)
  rintro j x ⟨⟨w,l,m⟩,_⟩
  have bound := g.rankLe (P.valid o w l) m
  rw [g.grades.stable o w l] at bound
  exact le_trans bound (le_trans (g.initial o).2 low)

theorem Delivered.read (g : Activated P raw rank s)
    (sel : Delivered P raw (F H) (chooseRow p raw A F H a n e) y)
    (o : P.ok (F (num 0)) a) (orig : (Env.slots p d).ok (F (num 0)) e)
    (hi : lt R H) (mark : le (num 2) R) (hr : le r R) :
    Available p raw A F H a n e y := by
  refine ⟨sel.1,?_⟩
  intro j G row edge fits
  have low := edge.dst.bound (zero_le _)
  refine ⟨P.extend (P.valid sel.1 row (lt_of_le_of_lt fits low)) fits low,?_⟩
  intro f x valf off atX
  constructor
  · intro m
    exact earlierRead g.rows o edge (le_trans hr (le_of_lt hi)) valf off atX
      ((sel.2 j _ x row fits low).mp m)
  intro hit yes
  obtain ⟨q,k,u⟩ := Relative.returning row edge hi
  obtain ⟨fixed,read⟩ := laterRead g.prior o u hr (le_of_lt hi)
    orig valf off atX hit yes
  have sm := lt_of_le_of_lt (T.act_mono (edge.dst.mono mark (le_of_lt hi))) u.low
  have lim := lt_of_le_of_lt (T.act_mono (edge.dst.mono (zero_le _) (le_of_lt hi))) u.low
  have ok : le (T.action k (S (F H))) (T.action q (G (num 0))) := by
    rw [u.comp.action]
    exact T.act_mono fits
  refine ⟨q,u.row,sm,?_⟩
  rw [fixed,P.mul sel.1 u.row row u.comp (lt_of_le_of_lt ok lim)]
  exact (sel.2 k _ x (u.comp.row u.row row) ok lim).mpr read

#print axioms Delivered.read
end LTF.TOP3.Command.Heredity
