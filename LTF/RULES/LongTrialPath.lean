import LTF.RULES.LongTrialFull

/-! Actual unshifted columns at any prescribed remaining duration.
A failed ordinary output is read with the all-zero assignment, before
a continuation whose length was chosen before the trial. -/
namespace LTF.RULES.LongTrial
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References

variable {M : Type} [Ops M] [IsPA M] {s t h b v q d H X i j n r l x : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}

def readTime (d r : M) := S (S (time r d))
def need (d r : M) := add (readTime d r) (S r)

theorem readBound (d r : M) : le (readTime d r) (need d r) := le_add_right ..

theorem lengthBound (d r : M) : le d (need d r) :=
  le_trans (grows _ _) (le_trans (le_of_lt (lt_succ_self _))
    (le_trans (le_of_lt (lt_succ_self _)) (readBound d r)))

section baseline
variable {L : Series T h H l}

private theorem unshifted (L : Series T h H l) (u : le i l) :
    Front s h H (image T (num 0) (L.col i)) :=
  (L.front i u).map (by rw [T.atZero (le_of_lt (L.front i u).top)]; exact (L.front i u).top)

noncomputable def ground (a : P.ok (L.col (num 0) (num 0)) x)
    (u : le i l) : Point L P where
  col := image T (num 0) (L.col i)
  time := i
  arg := x
  bound := u
  src := ⟨num 0,Row.zero T (L.front i u).base,rfl⟩
  front := unshifted L u
  valid := by
    have base : P.ok (T.action (num 0) (L.col (num 0) (num 0))) x := by
      rw [T.atZero (le_of_lt ((L.front (num 0) (zero_le _)).bound (zero_le _)))]
      exact a
    exact P.extend base (L.atMost (j := num 0) (zero_le i) u (unshifted L u).top)
      ((unshifted L u).bound (zero_le _))

theorem groundCol (a : P.ok (L.col (num 0) (num 0)) x) (u : le i l) (k : le j H) :
    (ground a u).col j = L.col i j := T.atZero (le_of_lt ((L.front i u).bound k))

theorem groundStep (a : P.ok (L.col (num 0) (num 0)) x)
    (u : le i l) (w : le j l) (e : j = add i n) :
    Point.Step n (ground a u) (ground a w) :=
  ⟨e,rfl,num 0,Row.zero T (L.front i u).base,rfl,rfl⟩

end baseline

def Read (c : Chain T h H l X) (g : Graded P raw rank s) (p : Env.Finite P b)
    (v : M) (hi : lt d H) (q r x : M) :=
  ∃ w y : Assign c g p d, w.time = readTime d r ∧ w.arg = x ∧
    (∀ j, le j H → w.col j = c.series.col (readTime d r) j) ∧
    (verdict c g p v hi q).pos w ∧ Point.Step (S r) w y

theorem readAt (out : Output d r q (Test.top _) (verdict c g p v hi))
    (a : (allSlots g p d).ok (c.series.col (num 0) (num 0)) x)
    (len : le (need d r) l) : Read c g p v hi q r x := by
  have bound := le_trans (readBound d r) len
  refine ⟨ground a bound,ground a len,rfl,rfl,fun j e => groundCol a bound e,?_,
    groundStep a bound len rfl⟩
  exact out (ground a (zero_le _)) (ground a bound)
    (groundStep a (zero_le _) bound (zero_add _).symm) trivial

def Scenario (c : Chain T h H l X) (d q : M) :=
  ∃ hi : lt d H, ∃ b : M, ∃ P : Slots T h M, ∃ raw : Tri M, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s, ∃ x v : M,
      (allSlots g p d).ok (c.series.col (num 0) (num 0)) x ∧
      (∀ i, lt i d → Env.At d b x i (Names.beta (num 0))) ∧
      Certified c g p v d ∧ Legal c g p v hi ∧
      ∀ r, le (need d r) l →
        BadRow c g p v hi r ∨
        Output d r q (Test.top _) (verdict c g p v hi) ∧ Read c g p v hi q r x

theorem scenario (c : Chain T h H l X) (pos : lt (num 1) h)
    (hi : lt d H) (proof : Checked d q) (outer : MatrixSourceOuter.Outer q) : Scenario c d q := by
  have start := lt_trans zero_lt_one pos
  obtain ⟨b,P,raw,rank,p,g⟩ := LayerCode.build T start s
  have f := c.series.front (num 0) (zero_le _)
  have base : Names.Ok s (c.series.col (num 0) (num 0)) (Names.beta (num 0)) :=
    ⟨f.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le start f.start)⟩
  obtain ⟨x,ok,init⟩ := Env.seed (finite g p) d (oldPresent g p base)
  obtain ⟨v,tbl,logic⟩ := written c g p hi
  refine ⟨hi,b,P,raw,rank,p,g,x,v,ok,init,tbl,logic,?_⟩
  intro r len
  rcases classify tbl logic pos proof outer r with row|out
  · exact .inl row
  exact .inr ⟨out,readAt out ok len⟩

#print axioms readAt
#print axioms scenario
end LTF.RULES.LongTrial
