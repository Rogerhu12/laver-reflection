import LTF.GROWTH.Small.Output

/-! Assign all 33 slots at once. Slot 31, the older packed trial,
does not occur in Realizes; the component data are used directly. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open LTF.D.Internal.Supply (slots)
open LTF.TOP3.Command (Saved)

def loadStrip {N : Nat} (u : Strip M) (e : Fin N → M) : Fin (N+10) → M :=
  ext u.cap (ext u.f (ext u.e (ext u.d (ext u.c (ext u.b (ext u.a
    (ext u.code (ext u.peak (ext u.p e)))))))))

def fill (H s c T t prev base a B X h n : M) (u v : Strip M) : Fin 33 → M :=
  loadStrip v (loadStrip u
    (ext a (ext base (ext prev (ext t (ext T (ext c (ext s (ext H (ext B
      (ext X (ext h (ext (num 0) (ext n Fin.elim0))))))))))))))

variable {B X T' prev base h : M} {U V : Strip M}

theorem realize (e : S n = l) (high : lt (num 5) H) (len : le l H)
    (p : S h = H) (f : TOP3.Trial.Table s c)
    (first : Digit s B h prev) (last : Digit s B H base)
    (d : Digit (pow s (S H)) X (num 0) T') (orb : LTF.GROWTH.Trial.Orbit s c H B)
    (q : Usable l H s c B X) (g : Chain l H s c a X)
    (v : Input H s c T' t prev base a U V) :
    LTF.GROWTH.Trial.Realizes (fill H s c T' t prev base a B X h n U V) l := by
  subst l
  let ρ := fill H s c T' t prev base a B X h n U V
  refine ⟨rfl,high,len,p,f,first,last,d,orb,?_,?_,?_⟩
  · exact (satUsable ρ (Laver.Arith.next slots.count) slots.w.H slots.w.s slots.w.M
      slots.B slots.X).mpr q
  · exact (satChain ρ (Laver.Arith.next slots.count) slots.w.H slots.w.s slots.w.M
      slots.w.P slots.X).mpr g
  exact output ρ slots.w v

#print axioms realize
end LTF.GROWTH.Small
