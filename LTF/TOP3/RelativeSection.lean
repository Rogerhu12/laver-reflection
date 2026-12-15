import LTF.TOP3.RelativeOmega

/-! The index-one comparison passes the omega-section test.
The raw rows at the source and destination need not be equal. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

open Names (omega)

theorem sectionEq (J : Tower L R g m) (d : le (one M) m)
    (p : lt (num 1) h) (e : Trace L (S n) F C)
    (o : P.ok (C (num 0)) y) (k : g y = one M)
    (a : Section P raw (F (num 0)) y) :
    (J.level (one M)).holds (omega M,y) C := by
  have hi := J.low d
  have seen := e.ends hi
  have b : Names.Ok s (C (num 0)) (omega M) :=
    ⟨e.stop.bound (zero_le _),Names.omegaDepth (lt_of_lt_of_le p e.stop.start)⟩
  have l := J.original.first.mpr b
  apply (J.next d seen l.1 o).mpr
  refine ⟨⟨l.2.symm ▸ zero_le _,.inr k,fun _ t => (succ_ne_zero _ (k.symm.trans t)).elim⟩,?_⟩
  intro j w m no
  rw [add_zero] at m
  rw [firstRank] at hi
  have f := (e.stop.cut hi).map m
  have top := f.bound (zero_le _)
  have s0 := seenPush seen w top
  have q := P.valid o w top
  have t := P.valid l.1 w top
  have g₁ : le (g (P.push j y)) (one M) :=
    .inr ((J.grades.stable o w top).trans k)
  have g₂ : le (g (P.push j (omega M))) (one M) := by
    rw [J.grades.stable l.1 w top,l.2]
    exact zero_le _
  have mx := J.mapOmega p e.stop w top
  have mb : Names.Ok s (image T j C (num 0)) (omega M) :=
    ⟨top,Names.omegaDepth (lt_of_lt_of_le p f.start)⟩
  have low : lt (T.action j (F (num 0))) s :=
    lt_of_le_of_lt (T.act_mono (le_of_lt
      (e.forward.before (zero_le _) (zero_le _)))) top
  rcases no with ⟨x,u,hit,neg⟩ | ⟨x,u,hit,neg⟩
  · have gt := (J.readZero s0 top u t g₂).mp hit
    rw [mx] at gt
    obtain ⟨x₀,ok⟩ := (J.original.entry mb _).mp gt
    exact J.projected d p e.forward o k a seen w m x₀ ok neg
  have gt := (J.readZero s0 top u q g₁).mp hit
  have h := (a j w low _ _).mp gt
  have x₀ := (J.original.first.mpr h.2).2
  have small := J.original.first.mp ⟨u,x₀⟩
  have yes : raw (image T j C (num 0)) x (P.push j (omega M)) := by
    rw [mx]
    exact (J.original.entry mb _).mpr ⟨small,h.1⟩
  have cap : le (S (add (num 0) (num 0))) (two M) := by
    rw [add_zero]
    exact le_of_lt (lt_succ_self _)
  exact (J.mem (num 0)).clash (x := (x,P.push j (omega M))) (f.cut cap) ⟨u,t⟩
    ((J.readZero s0 top u t g₂).mpr yes) neg

theorem visible (T : Table s t) (p : lt (num 0) h) (k : lt (num 1) h)
    (f : le h u) (l : lt (S u) s) :
    let q := Names.finite T p
    let A := Heredity.layer q (num 0)
    let E := Heredity.members q (Heredity.ground s)
    let g := Heredity.grade (Names.cap T p) (num 0) (fun _ => num 0)
    ∃ y, A.ok (S u) y ∧ g y = one M ∧ Section A E u y := by
  let q := Names.finite T p
  have us := lt_trans (lt_succ_self _) l
  have b : Names.Ok s u (omega M) := ⟨us,Names.omegaDepth (lt_of_lt_of_le k f)⟩
  obtain ⟨z,t,rd⟩ := (Names.rawFamily p b).package q f us
  refine ⟨add (Names.cap T p) z,.inr ⟨zero_le _,l,z,rfl,t⟩,
    Heredity.gradeTop _ _ _ _,?_⟩
  intro j w m v x
  change Heredity.members q (Heredity.ground s) _ _
    (Heredity.push q j (add (Names.cap T p) z)) ↔ _
  rw [Heredity.pushNew,Heredity.membersNew,rd j x w m,
    Names.rawOmega k (lt_of_le_of_lt f us) w m,Names.memOmega]

#print axioms sectionEq
#print axioms visible
end Tower
end LTF.TOP3.Command.Relative
