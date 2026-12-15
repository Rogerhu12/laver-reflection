import LTF.TOP3.RelativeLower
import LTF.TOP3.HereditaryFixed
import LTF.TOP3.NameExt

/-! The enlarged layer compares old objects by their actual members.
A single available next column supplies all the tests needed to
recover literal equality of old labels. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (layer members ground groundRows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n j x y z u v : M}
  {T : Table s t} {L : Series T h H l} {C D : M → M}

noncomputable abbrev large (T : Table s t) (pos : lt (num 0) h) :=
  layer (Names.finite T pos) (num 0)

abbrev extra (T : Table s t) (pos : lt (num 0) h) :=
  members (Names.finite T pos) (ground s)

theorem enlarged (T : Table s t) (pos : lt (num 0) h) :
    Heredity.Rows (large T pos) (extra T pos) :=
  Heredity.rows (Names.finite T pos) (num 0) (groundRows T pos)

variable (pos : lt (num 0) h)

theorem lowerExtra (a : (large T pos).ok u x) (c : (large T pos).ok u y)
    (d : le u v) (b : lt v s)
    (m : extra T pos v x y) : extra T pos u x y := by
  let p := Names.finite T pos
  have q := Heredity.memberOld p (groundRows T pos) ((large T pos).extend c d b) m
  have o := (Heredity.old p (p.small q)).mp a
  rcases m with ⟨l,k⟩|g
  · exact .inl ⟨l,o,k.2⟩
  exact .inr g

theorem extraDown (T : Table s t) (pos : lt (num 0) h) :
    Down (large T pos) (extra T pos) :=
  fun a b e u m => lowerExtra pos a b e u m

noncomputable abbrev joined (T : Table s t) (pos : lt (num 0) h) :=
  lowEq (enlarged T pos) (extraDown T pos)

noncomputable abbrev complete (T : Table s t) (pos : lt (num 0) h) :=
  lowMem (enlarged T pos) (extraDown T pos)

theorem liftOld (a : (Names.slots T pos).ok u x) (w : Row T h j)
    (m : lt (T.action j u) s) :
    (Names.slots T pos).ok (T.action j u) ((large T pos).push j x) := by
  let p := Names.finite T pos
  change (Names.slots T pos).ok _ (Heredity.push p j x)
  rw [Heredity.pushOld p (p.small a)]
  exact (Names.slots T pos).valid a w m

theorem oldNegative
    (a : (Names.slots T pos).ok (C (num 0)) x)
    (b : (Names.slots T pos).ok (C (num 0)) y)
    (no : ¬ H6.Names.mem x y) : lowBad (large T pos) (extra T pos) (C (num 0)) x y := by
  intro j w l m
  let p := Names.finite T pos
  change members p (ground s) _ (Heredity.push p j x) (Heredity.push p j y) at m
  rw [Heredity.pushOld p (p.small a),Heredity.pushOld p (p.small b),
    Heredity.membersOld p (p.small ((Names.slots T pos).valid b w l))] at m
  exact no ((Names.respects pos a b w l).2.mpr m.2)

theorem agreeOld (f : Front s h (S (num 0)) C)
    (a : (Names.slots T pos).ok (C (num 0)) x)
    (b : (Names.slots T pos).ok (C (num 0)) y)
    (c : (Names.slots T pos).ok (C (num 0)) z)
    (q : (joined T pos).holds (x,y) C)
    (t : H6.Names.mem z x) : H6.Names.mem z y := by
  apply Classical.byContradiction
  intro no
  exact noLowMiss (enlarged T pos) (extraDown T pos) f (.inl a) (.inl b) q
    ⟨z,.inl c,.inl ⟨(Names.finite T pos).small a,c,t⟩,
      oldNegative pos (C := C) c b no⟩

theorem literal (e : Trace L (S n) C D) (hi : le (S (num 0)) H)
    (a : (Names.slots T pos).ok (C (num 0)) x)
    (b : (Names.slots T pos).ok (C (num 0)) y)
    (q : (joined T pos).holds (x,y) C) : x = y := by
  have eq := e.retain (A := joined T pos) hi (.inl a) (.inl b) q
  have f := e.stop.cut hi
  apply Names.ext a.2 b.2
  intro z g
  have l := succ_le_of_lt (e.forward.before (zero_le _) (zero_le _))
  have o : (Names.slots T pos).ok (D (num 0)) z :=
    ⟨e.stop.bound (zero_le _),g.mono l l⟩
  exact ⟨agreeOld pos f (e.keep a) (e.keep b) o eq,
    agreeOld pos f (e.keep b) (e.keep a) o (lowSymm (enlarged T pos) (extraDown T pos) eq)⟩

theorem recover (e : Trace L (S n) C D) (hi : le (S (num 0)) H)
    (a : (Names.slots T pos).ok (C (num 0)) x)
    (b : (large T pos).ok (C (num 0)) y)
    (q : (complete T pos).holds (x,y) C) :
    extra T pos (C (num 0)) x y := by
  obtain ⟨z,k,t⟩ := q
  have c := Heredity.memberOld (Names.finite T pos) (groundRows T pos) b k
  rwa [literal pos e hi a c t]

#print axioms literal
#print axioms recover
end LTF.TOP3.Command.Relative
