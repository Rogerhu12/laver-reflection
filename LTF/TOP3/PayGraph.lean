import LTF.TOP3.Response

/-! T3-R. Uniform reserves for the value graph at arbitrary output
names. Wrong witnesses to an operand fail the corresponding conjunct
and place no demands on the remaining conjuncts. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (Next)
open LTF.I.Translate.Internal
open LTF.SUPPLY.TranslatePositive (Input high_ne_low fresh_ne fresh_more)
open LTF.SUPPLY.Output (conjLeft_lt conjRight_lt)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
open LTF.A.Model.Cutoff

def GraphAt (d a p z v b : M) := ∀ e, Input a d e → Room e p b →
  ∀ x, Lookup e z x → Response e p (x = History.beta v)

def Graph (d a p z v : M) := Large (GraphAt d a p z v)

def ClaimAt (d a p : M) (P : Prop) (b : M) :=
  ∀ e, Input a d e → Room e p b → Response e p P

def Claim (d a p : M) (P : Prop) := Large (ClaimAt d a p P)

theorem variableGraph (entry : Gets a i v) (l z : M) :
    Graph (add l (S i)) a (bin 0 (high l) z) z v := by
  refine ⟨num 0,fun b _ e input _ x hx => ?_⟩
  have depth : add l (S i) = add i (S l) := by
    rw [add_succ,add_succ,add_comm l i]
  exact (Response.eq (input.2 i l depth _ entry) hx).change eq_comm

theorem zeroGraph (hz : Fresh d j z) : Graph d a (emptyAt z) z (num 0) := by
  obtain ⟨i,rfl,_,_⟩ := hz
  refine ⟨num 5,fun b small e _ r x hx => ?_⟩
  apply r.localize 0 (high_ne_low i 0 (by decide)) hx
  intro t m rt
  obtain ⟨θ,ok⟩ := Binders.assignmentAt rt.1
  rw [Diagonal.unique m.1.1 (ok 0)]
  exact ((decidesEmpty b (le_of_lt small) θ 0).toResponse ok rt).change (beta_iff ..)

theorem Room.sub (r : Room e (someAt (high j) (conj p q)) b) (h : le d j)
    (input : Input a d e) (child : GraphAt d a p (high j) v b)
    (pay : le (History.beta v) b)
    (f : ∀ t, Next e (high j) (History.beta v) t → Input a d t → Room t q b →
      Response t q P) : Response e (someAt (high j) (conj p q)) P := by
  apply r.pick (Names.finite_dom v (num 0)) (le_trans pay (le_of_lt r.size.1))
  intro y _ t m rt
  have it := input.fresh h m.1
  apply (child t it (rt.down (conjLeft_lt ..)) y m.1.1).both
  intro eq
  subst y
  exact f t m it (rt.down (conjRight_lt ..))

theorem successorGraph (bound : le d j) (hz : Fresh d j z)
    (child : Graph d a p (high j) v) : Graph d a (succAt j z p) z (S v) := by
  obtain ⟨i,rfl,lo,hi⟩ := hz
  apply (Large.both child (Large.bound (History.beta v))).map
  rintro b ⟨g,paid⟩ e input r x hx
  apply r.sub bound input g (le_of_lt paid)
  intro t m _ rt
  have xt := m.1.2 _ (fresh_ne ⟨i,rfl,lo,hi⟩) x hx
  apply rt.localize 0 (high_ne_low j 0 (by decide)) m.1.1
  intro u n ru
  apply ru.localize 1 (high_ne_low i 1 (by decide)) (n.1.2 _ (high_ne_low i 0 (by decide)) _ xt)
  intro s k rs
  have h := k.1.2 (num 0) (fun eq => Nat.zero_ne_one (num_inj.mp eq)) _ n.1.1
  obtain ⟨θ,ok⟩ := Binders.assignmentAt rs.1
  have one := (beta_iff (θ 0) v).mpr (Diagonal.unique (ok 0) h)
  rw [Diagonal.unique k.1.1 (ok 1)]
  exact ((decidesSucc b θ 0 1 one).toResponse ok rs).change (beta_iff ..)

theorem adjacent (j : M) : high j ≠ high (S j) :=
  fresh_ne (d := j) ⟨j,rfl,le_refl _,lt_succ_self _⟩

theorem Room.two {s : M} (r : Room e (twoAt j p q s) b) (h : le d j)
    (input : Input a d e) (left : GraphAt d a p (high j) v b)
    (right : GraphAt d a q (high (S j)) w b)
    (pay : le (History.beta v) b) (other : le (History.beta w) b)
    (f : ∀ t u, Next e (high j) (History.beta v) t →
      Next t (high (S j)) (History.beta w) u → Room u s b → Response u s P) :
    Response e (twoAt j p q s) P := by
  apply r.pick (Names.finite_dom v (num 0)) (le_trans pay (le_of_lt r.size.1))
  intro x _ t m rt
  apply rt.pick (Names.finite_dom w (num 0)) (le_trans other (le_of_lt rt.size.1))
  intro y _ u n ru
  have iu := (input.fresh h m.1).fresh (le_trans h (le_of_lt (lt_succ_self j))) n.1
  have rr := ru.down (conjRight_lt ..)
  have hx := n.1.2 _ (adjacent j) x m.1.1
  apply Response.change _ (and_left_comm)
  apply (left u iu (ru.down (conjLeft_lt ..)) _ hx).both
  intro ex
  apply (right u iu (rr.down (conjLeft_lt ..)) _ n.1.1).both
  intro ey
  subst x
  subst y
  exact f t u m n (rr.down (conjRight_lt ..))

#print axioms zeroGraph
#print axioms successorGraph
#print axioms Room.two
end LTF.TOP3.Signs
