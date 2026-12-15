import LTF.CHOICE.ArDef
import LTF.B.FromTape.TranslateRows

namespace LTF.CHOICE
open LTF.A.Model LTF.DESCENT LTF.G LTF.CHOICE.Arithmetic LTF.B.FromTape LTF.B.FromTape.Translate
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {s : Z → Z → Prop} {e f g h i j z u : M} {x y t : X}

theorem higher (d : ¬ lt z h) : ¬ lt (S z) h :=
  fun q => d (lt_trans (lt_succ_self _) q)

theorem away (h : lt i j) : i ≠ j := fun e => lt_irrefl _ (e ▸ h)

theorem evalVar (a : lt i h) : Evaluates w h e z (Source.equal z i) (w.value e i) := by
  intro f d
  exact (w.eqAt z i f).trans (by rw [d _ a])

theorem evalEmpty (B : Base w.mem) (k : EmptyAt w.mem x) :
    Evaluates w h e z (emptyAt z) x := by
  intro f _
  have d : Reading.Saved w f (S z) z (w.value f z) := ⟨lt_succ_self _,rfl⟩
  apply Iff.trans (Reading.empty d)
  exact ⟨fun a => B.ext _ _ (fun q => iff_of_false (a q) (k q)),fun a => by rw [a]; exact k⟩

theorem evalSucc (B : Base w.mem) (d : ¬ lt z h) (a : Evaluates w h e (S z) g x)
    (k : Next w.mem x y) : Evaluates w h e z (Graph.nextValue z g) y := by
  intro f m
  refine (w.someAt (S z) (Source.andS g (Graph.succZ (S z) z (S (S z)))) f).trans ?_
  have eq (b : X) : w.holds (Source.andS g (Graph.succZ (S z) z (S (S z))))
      (w.put f (S z) b) ↔ b = x ∧ Next w.mem b (w.value f z) := by
    refine (w.conjAt _ _ _).trans (and_congr ?_ ?_)
    · rw [a _ (m.high (higher d) b),w.here]
    exact Reading.successor (Reading.Saved.here ..)
      ((show Reading.Saved w f (S z) z (w.value f z) from ⟨lt_succ_self _,rfl⟩).up b)
  simp only [eq]
  constructor
  · rintro ⟨b,rfl,n⟩
    exact B.ext _ _ (fun p => (n p).trans (k p).symm)
  intro a
  exact ⟨x,rfl,by rw [a]; exact k⟩

def ReadsOp (w : World M X) (F : M → M → M → Graph.Z M) (R : X → X → X → Prop) :=
  ∀ {e k i j l x y z}, Reading.Saved w e k i x → Reading.Saved w e k j y →
    Reading.Saved w e k l z → Reading.Means w e k (F i j l) (R x y z)

theorem evalBinary {F : M → M → M → Graph.Z M} {R : X → X → X → Prop}
    (r : ReadsOp w F R) (d : ¬ lt z h)
    (a : Evaluates w h e (S z) g x) (b : Evaluates w h e (S (S z)) u y)
    (o : ∀ v, R x y v ↔ v = t) :
    Evaluates w h e z (Graph.binaryValue F z g u) t := by
  intro f m
  let i := S z
  let j := S i
  let l := F i j z (S j)
  let q := Source.andS g (Source.andS u l)
  refine (w.someAt i (Source.exS j q) f).trans ?_
  have inner (c n : X) : w.holds q (w.put (w.put f i c) j n) ↔
      c = x ∧ n = y ∧ R c n (w.value f z) := by
    let A := w.put (w.put f i c) j n
    have k : Fixed w h e A := (m.high (higher d) c).high (higher (higher d)) n
    refine (w.conjAt g _ A).trans (and_congr ?_ ((w.conjAt u l A).trans (and_congr ?_ ?_)))
    · rw [a _ k]
      dsimp [A]
      rw [w.other _ _ (away (lt_succ_self i)),w.here]
    · rw [b _ k]
      exact by dsimp [A]; rw [w.here]
    have p : Reading.Saved w f i z (w.value f z) := ⟨lt_succ_self _,rfl⟩
    exact r ((Reading.Saved.here w f i c).up n) (Reading.Saved.here ..) ((p.up c).up n)
  have middle (c : X) := (w.someAt j q (w.put f i c)).trans (exists_congr (inner c))
  apply Iff.trans (exists_congr middle)
  constructor
  · rintro ⟨c,n,rfl,rfl,p⟩
    exact (o _).mp p
  exact fun p => ⟨x,y,rfl,rfl,(o _).mpr p⟩

#print axioms evalBinary
end LTF.CHOICE
