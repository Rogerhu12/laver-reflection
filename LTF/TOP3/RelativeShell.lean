import LTF.TOP3.RelativeRigid

/-! A class with a literal reading can be lifted one comparison
for sets whose members are all already present. This applies to
finite pairs and numerical tables, without requiring that an arbitrary
mixed set have a representative in the original domain. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

open Names (Ok Depth beta omega Pairing)
open Heredity (Original)
variable {rank : M → M} {B : M → Prop}

structure Shell (B : M → Prop) (x : M) : Prop where
  below : ∀ {u}, Depth u u x → Names.Bounded u x
  child : ∀ {z}, H6.Names.mem z x → B z

theorem Shell.member (x' : Shell B x) (a : Ok s u x) (r : H6.Names.mem z x) :
    Ok s u z := ⟨a.1,x'.below a.2 z r⟩

theorem Shell.pair (a : B x) (b : B y) (r : Pairing x y z) : Shell B z where
  below d := Names.Pairing.small r d
  child := by
    intro w t
    rcases (r w).mp t with rfl|rfl
    · exact a
    exact b

namespace Rigid
variable {J : Scale L R A m}

theorem fixShell (o : Original P raw rank) (pos : lt (num 0) h)
    (r : Rigid J i B) (l : le h u) (a : Ok s u x) (d : Shell B x) (w : Row T h j)
    (k : lt (T.action j u) s) : P.push j x = x := by
  have fixed {z} (e : H6.Names.mem z x) : Names.push s t j z = z :=
    (o.step (d.member a e) w k).symm.trans (r.fixed l (d.member a e) (d.child e) w k)
  rw [o.step a w k]
  have f := Names.action pos a w k
  have up := T.act_ge (le_of_lt a.1) j
  apply H6.Names.extensional f.2.2.real (a.2.mono up up).real
  intro z
  constructor
  · intro t
    obtain ⟨y,g,m⟩ := (d.below a.2).inverse
      (Names.faithful pos (lt_of_le_of_lt (zero_le _) a.1) w) f.1 t
    have q : z = y := (Names.push_eq m).symm.trans (fixed g)
    rwa [q]
  intro t
  have z' := (Names.respects pos (d.member a t) a w k).2.mp t
  rwa [fixed t] at z'

theorem nonmember (o : Original P raw rank) (pos : lt (num 0) h)
    (r : Rigid J i B) (d : le i m)
    (f : Seen L (S (spanSize i)) C) (a : Ok s (C (num 0)) x)
    (b : Ok s (C (num 0)) y) (x' : B x) (y' : Shell B y) (v : ¬ H6.Names.mem x y) :
    (J.mem i).deny.holds (x,y) C := by
  intro j w k t
  have g := f.front (J.forbid d)
  have l := (g.map k).bound (zero_le _)
  have p := T.act_ge (le_of_lt b.1) j
  change (J.mem i).holds (P.push j x,P.push j y) _ at t
  rw [r.fixed g.start a x' w l,r.fixShell o pos g.start b y' w l] at t
  obtain ⟨z,e,q⟩ := t
  have u : Ok s (T.action j (C (num 0))) y := ⟨l,b.2.mono p p⟩
  obtain ⟨z',me⟩ := (o.entry u z).mp e
  have eq := r.literal ((f.map w k).cut (J.forbid d) (le_of_lt (lt_succ_self _)))
    ⟨l,a.2.mono p p⟩ z' x' (y'.child me) q
  exact v (eq.symm ▸ me)

theorem subset (o : Original P raw rank) (pos : lt (num 0) h)
    (r : Rigid J i B) (d : le (S i) m)
    (f : Seen L (spanSize (S i)) C) (a : Ok s (C (num 0)) x)
    (b : Ok s (C (num 0)) y) (x' : Shell B x) (y' : Shell B y)
    (p : (J.level (S i)).holds (x,y) C) (t : H6.Names.mem z x) : H6.Names.mem z y := by
  have q := (o.first.mpr a).1
  have w := (o.first.mpr b).1
  have hi := J.low d
  have k := spanStep (lt_succ_self i)
  have l := le_of_lt (lt_of_lt_of_le (lt_succ_self _) k)
  have u := le_trans (le_of_lt (lt_succ_self _)) l
  have v := le_of_lt (lt_of_lt_of_le (lt_succ_self _) d)
  have g := x'.member a t
  have e := (o.entry a z).mpr ⟨g,t⟩
  apply Classical.byContradiction
  intro no
  exact noMiss (J.mem i) ((f.front hi).cut k) q w
    (((J.law d f q w).mp p).2 i (lt_succ_self _))
    ⟨z,(o.first.mpr g).1,J.hit v (f.cut hi u) q e,
      r.nonmember o pos v (f.cut hi l) g b (x'.child t) y' no⟩

theorem shell (o : Original P raw rank) (pos : lt (num 0) h)
    (r : Rigid J i B) (d : le (S i) m) : Rigid J (S i) (Shell B) where
  fixed a b c w k := r.fixShell o pos a b c w k
  literal := by
    intro C x y f a b x' y' p
    have v := J.symm d f (o.first.mpr a).1 (o.first.mpr b).1 p
    exact H6.Names.extensional a.2.real b.2.real (fun _ =>
      ⟨r.subset o pos d f a b x' y' p,r.subset o pos d f b a y' x' v⟩)

#print axioms shell
end Rigid
end LTF.TOP3.Command.Relative
