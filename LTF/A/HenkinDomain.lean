import LTF.A.HenkinLogic
import LTF.A.Model

/-!
# The equality quotient of coherent families

The stagewise arithmetic operations respect eventual provable equality.
Choosing representatives thus implements the quotient operations, and the
truth lemma can be stated on arbitrary sequences without testing equality
of raw syntax trees.
-/
namespace LTF.A.Model.Henkin
open Laver.Arith (Term Form Proof PA)
variable {n : Nat} {p : Form 0} {x y z w : Seq}

def Eqv (p : Form 0) (x y : Seq) :=
  Ev (fun i => Proof (chain p i) (.eq (x.t i) (y.t i)))

def Less (p : Form 0) (x y : Seq) :=
  Ev (fun i => Proof (chain p i) (.lt (x.t i) (y.t i)))

theorem Eqv.refl (x : Seq) : Eqv p x x := Ev.always fun _ => .refl _
theorem Eqv.symm (h : Eqv p x y) : Eqv p y x :=
  Ev.mp h (fun _ e => Outer.symm e)
theorem Eqv.trans (h : Eqv p x y) (g : Eqv p y z) : Eqv p x z :=
  Ev.mp (Ev.both h g) (fun _ e => Outer.trans e.1 e.2)

def rel (p : Form 0) : Setoid Seq where
  r := Eqv p
  iseqv := ⟨Eqv.refl,Eqv.symm,Eqv.trans⟩

def lit (i : Nat) : Seq :=
  ⟨fun _ => .num i, Ev.always fun _ => rfl⟩

def plus (x y : Seq) : Seq where
  t i := .add (x.t i) (y.t i)
  steady := (x.steady.both y.steady).mp (fun _ e => by rw [e.1,e.2]; rfl)

def times (x y : Seq) : Seq where
  t i := .mul (x.t i) (y.t i)
  steady := (x.steady.both y.steady).mp (fun _ e => by rw [e.1,e.2]; rfl)

def power (x y : Seq) : Seq where
  t i := .pow (x.t i) (y.t i)
  steady := (x.steady.both y.steady).mp (fun _ e => by rw [e.1,e.2]; rfl)

theorem Eqv.plus (h : Eqv p x y) (g : Eqv p z w) : Eqv p (plus x z) (plus y w) :=
  Ev.mp (Ev.both h g) (fun _ e => Outer.addCong e.1 e.2)
theorem Eqv.times (h : Eqv p x y) (g : Eqv p z w) : Eqv p (times x z) (times y w) :=
  Ev.mp (Ev.both h g) (fun _ e => Outer.mulCong e.1 e.2)
theorem Eqv.power (h : Eqv p x y) (g : Eqv p z w) : Eqv p (power x z) (power y w) :=
  Ev.mp (Ev.both h g) (fun _ e => Outer.powCong e.1 e.2)
theorem Eqv.less (h : Eqv p x y) (g : Eqv p z w) (l : Less p x z) : Less p y w :=
  Ev.mp (Ev.both (Ev.both h g) l) (fun _ e => Outer.ltCong e.1.1 e.1.2 e.2)

def Domain (p : Form 0) := Quotient (rel p)
def cls (p : Form 0) (x : Seq) : Domain p := Quotient.mk (rel p) x

theorem cls_eq : cls p x = cls p y ↔ Eqv p x y := by
  change Quotient.mk (rel p) x = Quotient.mk (rel p) y ↔ @Setoid.r Seq (rel p) x y
  exact ⟨Quotient.exact, Quotient.sound⟩

theorem represented (u : Domain p) : ∃ x, cls p x = u :=
  Quotient.inductionOn (s := rel p) u (fun x => ⟨x,rfl⟩)

noncomputable def rep (u : Domain p) : Seq := Classical.choose (represented u)
theorem cls_rep (u : Domain p) : cls p (rep u) = u := Classical.choose_spec (represented u)
theorem rep_cls (p : Form 0) (x : Seq) : Eqv p (rep (cls p x)) x :=
  cls_eq.mp (cls_rep _)

noncomputable instance domainOps (p : Form 0) : Ops (Domain p) where
  num i := cls p (lit i)
  add u v := cls p (plus (rep u) (rep v))
  mul u v := cls p (times (rep u) (rep v))
  pow u v := cls p (power (rep u) (rep v))
  lt u v := Less p (rep u) (rep v)

theorem cls_add (p : Form 0) (x y : Seq) : add (cls p x) (cls p y) = cls p (plus x y) :=
  cls_eq.mpr ((rep_cls p x).plus (rep_cls p y))
theorem cls_mul (p : Form 0) (x y : Seq) : mul (cls p x) (cls p y) = cls p (times x y) :=
  cls_eq.mpr ((rep_cls p x).times (rep_cls p y))
theorem cls_pow (p : Form 0) (x y : Seq) : pow (cls p x) (cls p y) = cls p (power x y) :=
  cls_eq.mpr ((rep_cls p x).power (rep_cls p y))
theorem cls_lt (p : Form 0) (x y : Seq) : lt (cls p x) (cls p y) ↔ Less p x y :=
  ⟨(rep_cls p x).less (rep_cls p y), (rep_cls p x).symm.less (rep_cls p y).symm⟩

def evalSeq (ρ : Family n) : Term n → Seq
  | .var i => ρ i
  | .num i => lit i
  | .add s t => plus (evalSeq ρ s) (evalSeq ρ t)
  | .mul s t => times (evalSeq ρ s) (evalSeq ρ t)
  | .pow s t => power (evalSeq ρ s) (evalSeq ρ t)

theorem at_stage (ρ : Family n) (t : Term n) (k : Nat) :
    (evalSeq ρ t).t k = t.sub (args ρ k) := by
  induction t <;> simp_all [evalSeq,args,Term.sub,lit,plus,times,power]

def assign (p : Form 0) (ρ : Family n) : Fin n → Domain p := fun i => cls p (ρ i)

theorem val_assign (p : Form 0) (ρ : Family n) (t : Term n) :
    val (assign p ρ) t = cls p (evalSeq ρ t) := by
  induction t <;> simp_all only [val,evalSeq,cls_add,cls_mul,cls_pow] <;> rfl

theorem assign_put (p : Form 0) (x : Seq) (ρ : Family n) :
    assign p (put x ρ) = ext (cls p x) (assign p ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem assign_rep (η : Fin n → Domain p) : assign p (fun i => rep (η i)) = η := by
  funext i
  exact cls_rep _

end LTF.A.Model.Henkin
