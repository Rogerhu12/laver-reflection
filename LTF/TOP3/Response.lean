import LTF.TOP3.GameNatural
import LTF.SUPPLY.OutputBounds
import LTF.SUPPLY.TranslatePositive

/-! T3-R. Composition at internal, possibly nonstandard target codes.
For an existential localization the unique relevant value can be
copied from the current assignment even if it exceeds the reserve. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (Next)
open LTF.I.Translate.Internal
open LTF.SUPPLY.TranslatePositive (Input high_ne_low fresh_ne fresh_more)
open LTF.SUPPLY.Output (conjLeft_lt conjRight_lt)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}

def Response (e p : M) (P : Prop) := (P → Pos p e) ∧ (¬ P → Neg p e)

theorem Response.change (h : Response e p P) (f : P ↔ Q) : Response e p Q :=
  ⟨fun q => h.1 (f.mpr q),fun nq => h.2 fun p => nq (f.mp p)⟩

theorem Response.negLeft (n : Neg p e) : Neg (conj p q) e :=
  Free.Intro.deny (Free.Intro.left n)

theorem Response.negRight (n : Neg q e) : Neg (conj p q) e :=
  Free.Intro.deny (Free.Intro.right (Free.Intro.negate n))

theorem Response.both (h : Response e p P) (k : P → Response e q Q) :
    Response e (conj p q) (P ∧ Q) := by
  refine ⟨fun pq => Free.Intro.both (h.1 pq.1) ((k pq.1).1 pq.2),?_⟩
  intro no
  by_cases hp : P
  · exact negRight ((k hp).2 fun hq => no ⟨hp,hq⟩)
  · exact negLeft (h.2 hp)

theorem Response.imp (h : Response e p P) (k : Response e q Q) :
    Response e (bin 3 p q) (P → Q) := by
  constructor
  · intro f
    by_cases hp : P
    · exact Free.Intro.right (k.1 (f hp))
    · exact Free.Intro.left (h.2 hp)
  · intro no
    have hp : P := Classical.byContradiction (fun n => no (fun p => (n p).elim))
    exact Free.Intro.denyImp (h.1 hp) (k.2 fun hq => no fun _ => hq)

theorem Response.eq (r : Lookup e i x) (s : Lookup e j y) :
    Response e (bin 0 i j) (x = y) :=
  ⟨(Free.equality r s).1.mpr,(Free.equality r s).2.mpr⟩

theorem Response.mem (r : Lookup e i x) (s : Lookup e j y) :
    Response e (bin 1 i j) (Names.mem x y) :=
  ⟨(Free.membership r s).1.mpr,(Free.membership r s).2.mpr⟩

theorem Room.pick (r : Room e (someAt i p) b)
    (dx : D x) (h : le x e)
    (f : ∀ y, D y → ∀ t, Next e i y t → Room t p b → Response t p (y = x ∧ P)) :
    Response e (someAt i p) P := by
  constructor
  · intro hp
    obtain ⟨t,m⟩ := Choice.nextExists e i x
    have rr : Room e (bin 4 i (unary 2 p)) b := r.down (Choice.negSmall _)
    have rc := rr.child dx m
    exact Free.Intro.witness (a := p) dx (permits dx h i (unary 2 p)) m
      ((f x dx t m (rc.down (Choice.negSmall _))).1 ⟨rfl,hp⟩)
  · intro no
    exact r.noWitness fun y dy t n rt => (f y dy t n rt).2 fun k => no k.2

theorem Room.localize (n : Nat) (r : Room e (loc n i p) b) (ne : i ≠ num n)
    (read : Lookup e i x)
    (f : ∀ t, Next e (num n) x t → Room t p b → Response t p P) :
    Response e (loc n i p) P := by
  apply r.pick (r.1 i x read) (le_of_lt (r.read read))
  intro y _ t m rt
  apply (Response.eq m.1.1 (m.1.2 _ ne _ read)).both
  rintro rfl
  exact f t m (rt.down (conjRight_lt ..))

theorem Decides.toResponse {θ : Env M} {f : B.Fm} (h : Decides b θ f P)
    (m : Readback.Matches e θ) (r : Room e (num f.code) b) :
    Response e (num f.code) P := by
  have d := Play.toSigns (p := f) m r
  exact ⟨fun hp => d.1 (h.1 hp),fun np => d.2 (h.2 np)⟩

theorem beta_iff (o : Base M) (v : M) : o = beta v ↔ o.val = History.beta v := by
  change o = beta v ↔ o.val = (beta v).val
  exact ⟨fun h => congrArg (fun z : Base M => z.val) h,fun h => Subtype.ext h⟩

theorem Room.natural (r : Room e (I.Translate.Internal.natural (high i)) b)
    (h : le (num 5) b) (read : Lookup e (high i) x) :
    Response e (I.Translate.Internal.natural (high i)) (∃ k, x = History.beta k) := by
  apply r.localize 0 (high_ne_low i 0 (by decide)) read
  exact fun _ m rt => naturalSigns rt h _ m.1.1

#print axioms Room.localize
#print axioms Room.natural
end LTF.TOP3.Signs
