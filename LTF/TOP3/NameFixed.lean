import LTF.TOP3.NameEmpty
import LTF.TOP3.NameFoundation

/-! T3-R. Stable hypotheses for universal commands. The tests
remember fixed parameters or a minimal member under every legal
assignment and column movement. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

noncomputable def naturalTest (L : Series T h H l) (p : lt (num 0) h) (d i k : M) :
    Test (frame L p d) :=
  constant L p d i (beta k) (fun _ m r => betaPush p m r k)

noncomputable def limitTest (L : Series T h H l) (p : lt (num 0) h)
    (d i : M) (l : lt (num 1) h) : Test (frame L p d) :=
  constant L p d i (omega M) (fun _ m r => omegaPush l m r)

noncomputable def minimumTest (L : Series T h H l) (p : lt (num 0) h) (d : M) :
    Test (frame L p d) where
  holds w := ∃ x y, Load w (num 0) x ∧ Load w (num 1) y ∧ Minimal x y
  stable := by
    rintro _ _ _ e ⟨x,y,b,c,t⟩
    exact ⟨x,y,b.stable e,c.stable e,t⟩
  cov := by
    intro w z hit yes
    change Point.Move w z at hit
    obtain ⟨j,r,c,b⟩ := hit
    obtain ⟨x,y,a,f,t⟩ := yes
    have m : lt (T.action j (w.col (num 0))) s := by
      change lt (image T j w.col (num 0)) s
      rw [← c]
      exact z.front.bound (zero_le _)
    exact ⟨_,_,Load.move a r m b,Load.move f r m b,t.moves p a.ok f.ok r m⟩

#print axioms naturalTest
#print axioms minimumTest
end LTF.TOP3.Command.Names
