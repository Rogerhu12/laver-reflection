import LTF.TOP2.BranchJointExtra

/-!
# Reading the fixed ordinal blocks through arbitrary Full representatives

Only the first coordinate needs to be below the fixed block. The
second may be an arbitrary admitted internal index. Each occurrence
of membership in the ordinal is read by unpacking the raw edge of
a matched representative at the current coordinate.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Blocks
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord before comparable mem_ord)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X n l r x y z a e f m q : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def Reads (w : Assign c g p d) (i x y : M) :=
  Names.Ok s (w.col (num 0)) (ord x y) ∧
    ∃ z, Env.At d b w.arg i z ∧ Full p raw (w.col (num 0)) z (ord x y)

theorem readsOld (a : atOld w i (ord x y)) : Reads w i x y :=
  ⟨a.2,_,a.1,fullSelf g p (oldOk g (oldPresent g p a.2))⟩

theorem Reads.edit (a : Reads w i x y) (hit : Alt j w u) (ne : i ≠ j) :
    Reads u i x y := by
  obtain ⟨ok,z,t,eq⟩ := a
  unfold Reads
  rw [← hit.2.1]
  exact ⟨ok,z,(hit.2.2 _ ne _).mp t,eq⟩

theorem Reads.later (a : Reads w i x y) (step : Point.Step n w u) : Reads u i x y := by
  obtain ⟨ok,z,t,eq⟩ := a
  have low : le (w.col (num 0)) (u.col (num 0)) := by
    rcases zero_le n with pos|e
    · exact le_of_lt ((Point.forward step pos).before (zero_le _) (zero_le _))
    rw [← e] at step
    rw [Point.same step]
    exact le_refl _
  have lim := u.front.bound (zero_le _)
  exact ⟨⟨lim,ok.2.mono low low⟩,z,by rw [step.2.1]; exact t,Full.raise g eq low lim⟩

def watch (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d i y : M) (small : lt x h) :
    Test (Point.frame c.series (Env.slots (finite g p) d)) where
  holds w := Reads w i x y
  stable := fun step a => a.later step
  cov := by
    rintro w u ⟨j,row,col,arg⟩ ⟨a,z,t,eq⟩
    have sm : lt (T.action j (w.col (num 0))) s := by
      change lt (image T j w.col (num 0)) s
      rw [← col]
      exact u.front.bound (zero_le _)
    have low := T.act_ge (le_of_lt a.1) j
    have bound := lt_trans small (lt_of_le_of_lt w.front.start a.1)
    have fixed : P.push j (ord x y) = ord x y :=
      (g.base.step a row sm).trans (Names.push_eq
        (Names.ordMove ((T.graph row.small _ _).mpr ⟨bound,bound,row.fix _ small⟩) _))
    have moved := Full.act g eq row sm
    rw [fixed] at moved
    unfold Reads
    rw [col,arg]
    exact ⟨⟨sm,a.2.mono low low⟩,_,Env.moved (finite g p) w.valid row sm t,moved⟩

theorem earlier (a : before x y z e) (b : before z e f m) : before x y f m := by
  rcases a with u|⟨rfl,u⟩ <;> rcases b with v|⟨rfl,v⟩
  · exact .inl (lt_trans u v)
  · exact .inl u
  · exact .inl v
  exact .inr ⟨rfl,lt_trans u v⟩

theorem firstSmall (a : before z e x y) (b : lt x h) : lt z h := by
  rcases a with u|⟨rfl,_⟩
  · exact lt_trans u b
  exact b

theorem compare (x y z e : M) :
    (x = z ∧ y = e) ∨ before x y z e ∨ before z e x y := by
  rcases lt_trichotomy x z with a|rfl|a
  · exact .inr (.inl (.inl a))
  · rcases lt_trichotomy y e with b|rfl|b
    · exact .inr (.inl (.inr ⟨rfl,b⟩))
    · exact .inl ⟨rfl,rfl⟩
    exact .inr (.inr (.inr ⟨rfl,b⟩))
  exact .inr (.inr (.inl a))

section
variable (tbl : Certified c g p v d) (high : lt d H)
include tbl high

theorem child (lo : lt (holds j i) d) (a : Reads w i x y)
    (hit : (verdict c g p v high (holds j i)).pos w) :
    ∃ z e, Reads w j z e ∧ before z e x y := by
  obtain ⟨v,hv⟩ := Env.Good.get w.valid (Names.lhs (j := 1) i lo)
  obtain ⟨ok,u,hu,eq⟩ := a
  have q := (fullMem (w := w) tbl high lo hv hu).1.mp hit
  obtain ⟨w',rawEdge,same⟩ := presentCongr g w.front.base
    (fullSelf g p (oldOk g (Env.Good.ok w.valid hv))) eq q
  obtain ⟨admit,mem⟩ := (g.base.entry ok _).mp rawEdge
  obtain ⟨z,e,rfl,prior⟩ := mem_ord.mp mem
  exact ⟨z,e,⟨admit,v,hv,same⟩,prior⟩

theorem edge (lo : lt (holds j i) d) (a : Reads w j z e)
    (b : Reads w i x y) (prior : before z e x y) :
    (verdict c g p v high (holds j i)).pos w := by
  obtain ⟨oa,u,hu,eu⟩ := a
  obtain ⟨ob,v,hv,ev⟩ := b
  apply (fullMem (w := w) tbl high lo hu hv).1.mpr
  apply presentCongr g w.front.base (Full.rev g eu) (Full.rev g ev)
  exact presentRaw g (oldOk g (oldPresent g p ob))
    ((g.base.entry ob _).mpr ⟨oa,comparable.mpr prior⟩)

theorem same (lo : lt (equal i j) d) (a : Reads w i x y) (b : Reads w j x y) :
    (verdict c g p v high (equal i j)).pos w := by
  obtain ⟨_,u,hu,eu⟩ := a
  obtain ⟨_,v,hv,ev⟩ := b
  exact (fullEq (w := w) tbl high lo hu hv).mpr (Full.chain g eu (Full.rev g ev))

end
#print axioms watch
#print axioms child
#print axioms edge
end LTF.TOP3.Command.Heredity.Expiry.Blocks
