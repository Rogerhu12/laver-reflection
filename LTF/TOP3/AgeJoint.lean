import LTF.TOP3.AgeFrame
import LTF.TOP3.OrbitReject

/-! An auxiliary frame and a trial point travel the same number of
steps. Compression may separately prescribe the remaining length on
the two coordinates. -/
namespace LTF.TOP3.Command.Age
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X W : Type} [Ops M] [IsPA M] {s t h H l n r m j K : M}
  {T : Table s t} {P : Slots T h X} {L : Series T h H l} {F : Frame M W}

abbrev Joint (L : Series T h H l) (P : Slots T h X) (_ : Frame M W) :=
  Point L P × W

def frame (L : Series T h H l) (P : Slots T h X) (F : Frame M W) :
    Frame M (Joint L P F) where
  Step n w z := Point.Step n w.1 z.1 ∧ F.Step n w.2 z.2
  Move w z := Point.Move w.1 z.1 ∧ F.Move w.2 z.2
  refl w := ⟨(Point.frame L P).refl w.1,F.refl w.2⟩
  split := by
    intro n m w z e
    obtain ⟨x,a,b⟩ := Point.split e.1
    obtain ⟨y,c,d⟩ := F.split e.2
    exact ⟨(x,y),⟨a,c⟩,b,d⟩

structure Opposed (A B : Test (frame L P F)) : Prop where
  clash : ∀ {w}, A w → B w → False
  shorten : ∀ {n m w z x y}, Point.Step (S n) w z → F.Step (S m) x y →
    ¬ B (z,y) → ∃ u v a b, Point.Move w u ∧ Point.Step n u v ∧
      F.Move x a ∧ F.Step m a b ∧ A (u,a)

variable {A B : Test (frame L P F)}

theorem Opposed.reject (a : Opposed A B) : Reject A B where
  clash := fun p q => a.clash p q
  abstracted := by
    intro Q n close w z e yes
    apply Classical.byContradiction
    intro no
    obtain ⟨u,v,x,y,d,t,g,k,h⟩ := a.shorten e.1 e.2 no
    exact close (w := (u,x)) (v := (v,y)) ⟨t,k⟩ ⟨Q.cov ⟨d,g⟩ yes,h⟩

structure Panel (L : Series T h H l) (P : Slots T h X) (F : Frame M W) (r : M) where
  width : W → M
  within : ∀ x, le (width x) r
  read : ∀ x, Prefix P (width x)
  lower : ∀ {x y} (w : Point L P), F.Move x y → (read x).holds w.arg w.col →
    (read y).holds w.arg w.col

namespace Panel
variable (f : Order F) (D : Panel L P F r)

def test (q : le r H) : Test (frame L P F) where
  holds w := (D.read w.2).holds w.1.arg w.1.col
  stable := by
    intro n w z e p
    exact D.lower z.1 (f.walk e.2) (((D.read w.2).test L
      (le_trans (D.within w.2) q)).stable (w := w.1) (v := z.1) e.1 p)
  cov := by
    intro w z e p
    exact D.lower z.1 e.2 (((D.read w.2).test L
      (le_trans (D.within w.2) q)).cov (w := w.1) (v := z.1) e.1 p)

def above : Panel L P (extend f) r where
  width x := D.width x.base
  within x := D.within x.base
  read x := D.read x.base
  lower := fun w p => D.lower w p.1

theorem aboveKeeps {k : M} (E : Panel L P F k) (q : le r H) (p : le k H)
    (d : Opposed (D.test f q) (E.test f p)) :
    Opposed ((D.above f).test (order f) q) ((E.above f).test (order f) p) where
  clash := by
    intro w a b
    exact d.clash (w := (w.1,w.2.base)) a b
  shorten := by
    intro n m w z x y s₀ e no
    have t : F.Step (ticks (S m) x.bound) x.base y.base := e.2
    rw [ticksSucc] at t
    obtain ⟨u,v,a,b,h,l,k,g,val⟩ := d.shorten s₀ t no
    obtain ⟨i,j,r',t',rfl⟩ := replay (n := m) (w := x) k ⟨b,g⟩
    exact ⟨u,v,i,j,h,l,r',t',val⟩

#print axioms aboveKeeps
end Panel
end LTF.TOP3.Command.Age
