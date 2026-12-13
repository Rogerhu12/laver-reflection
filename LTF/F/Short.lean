import Std

/-! Finite short-edge descent and totality of the three arithmetic
graphs. This is a model-level argument. The types of tests, names and
columns have not been replaced by PA formula codes here. -/

namespace LTF.F.Short

def Joint {C : Type} (pick : (C → Prop) → Prop) : Prop :=
  ∀ l : List (C → Prop), (∀ f ∈ l, pick f) → ∃ c, ∀ f ∈ l, f c

inductive Path {C : Type} (edge : C → C → Prop) : C → Nat → Prop where
  | stop (c : C) : Path edge c 0
  | step {c d : C} {n : Nat} :
      edge c d → Path edge d n → Path edge c (n+1)

/-- The column carries the parameters of the test, including their
transport. Safe actions use the relaxed final coordinate. -/
structure Tests (C J : Type) where
  edge : C → C → Prop
  full : C → Prop
  ready : C → Prop
  avail : C → Nat → Prop
  pos : C → Nat → Prop
  minus : C → Nat → Prop
  reject : C → Nat → Prop
  cmd : C → Prop
  safe : C → J → Prop
  act : C → J → C
  path : ∀ c n, full c → avail c n → Path edge c n
  down : ∀ c i, avail c (i+1) → avail c i
  move : ∀ c d, edge c d → cmd c → pos c 0 →
    cmd d ∧ pos d 0 ∧ ∀ i, avail c i → avail d i
  abstractNeg : ∀ c i, ready c → minus c i →
    ∃ d, edge c d ∧ full d ∧ reject d i
  transport : ∀ c j i, safe c j → cmd c → avail c i → reject c i →
    cmd (act c j) ∧ avail (act c j) i ∧ reject (act c j) i
  instantiate : ∀ c i, cmd c → avail c (i+1) →
    pos c i → reject c (i+1) → False
  relax : ∀ c d i, edge c d →
    (∀ j, safe c j → ¬ pos (act c j) i) → reject d i
  clash : ∀ c i, pos c i → reject c i → False

variable {C J N : Type}

theorem descend (T : Tests C J) {c : C} {n : Nat}
    (p : Path T.edge c n) (cmd : T.cmd c) (z : T.pos c 0)
    (a : T.avail c n) (r : T.reject c n) : False := by
  induction p with
  | stop c => exact T.clash c 0 z r
  | @step c d i e _ ih =>
    obtain ⟨cmd',z',up⟩ := T.move c d e cmd z
    apply ih cmd' z' (up i (T.down c i a))
    apply T.relax c d i e
    intro j hj h
    obtain ⟨q,u,v⟩ := T.transport c j (i+1) hj cmd a r
    exact T.instantiate _ i q u h v

/-- Inputs from the finite schedule for a single parameterized formula.
The second alternative records the three premises of a failed command. -/
structure Task (T : Tests C J) (z : N) (S : N → N → Prop) (P : N → Prop) where
  pick : (C → Prop) → Prop
  joint : Joint pick
  high : pick T.ready
  value : C → N → Nat
  zero : P z → pick (fun c => T.pos c 0)
  negative : ∀ x, ¬ P x →
    pick (fun c => T.avail c (value c x) ∧ T.minus c (value c x))
  blocked : N → Prop
  exclusive : ∀ x, P x → blocked x → False
  branch : pick T.cmd ∨ ∃ i j, S i j ∧ P i ∧ blocked j

theorem induce {T : Tests C J} {z : N} {S : N → N → Prop} {P : N → Prop}
    (q : Task T z S P) (base : P z)
    (step : ∀ i j, S i j → P i → P j) (x : N) : P x := by
  apply Classical.byContradiction
  intro hx
  rcases q.branch with h | ⟨i,j,s,b,r⟩
  · obtain ⟨d, hd⟩ := q.joint
      [T.ready, T.cmd, fun v => T.pos v 0,
        fun v => T.avail v (q.value v x) ∧ T.minus v (q.value v x)] (by
          intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl
          · exact q.high
          · exact h
          · exact q.zero base
          · exact q.negative x hx)
    have a := hd (fun v => T.avail v (q.value v x) ∧ T.minus v (q.value v x))
      (by simp)
    obtain ⟨e, he, full, r⟩ := T.abstractNeg d _ (hd T.ready (by simp)) a.2
    obtain ⟨cmd',z',up⟩ := T.move d e he (hd T.cmd (by simp))
      (hd (fun v => T.pos v 0) (by simp))
    have u := up _ a.1
    exact descend T (T.path e _ full u) cmd' z' u r
  · exact q.exclusive j (step i j s b) r

inductive Op where
  | add | mul | pow

def Op.run : Op → Nat → Nat → Nat
  | .add => fun a b => a + b
  | .mul => fun a b => a * b
  | .pow => fun a b => a ^ b

structure Numbers (N R : Type) where
  z : N
  v : R → N → Nat
  zero : ∀ r, v r z = 0
  pick : (R → Prop) → Prop
  joint : Joint pick
  successor : ∀ i, ∃ j, pick (fun r => v r j = v r i + 1)
  signs : ∀ (o : Op) x y w,
    pick (fun r => v r w = o.run (v r x) (v r y)) ∨
    pick (fun r => ¬ v r w = o.run (v r x) (v r y))

namespace Numbers

variable {R : Type} (D : Numbers N R)

def S (i j : N) := D.pick (fun r => D.v r j = D.v r i + 1)

def G (o : Op) (x y w : N) :=
  D.pick (fun r => D.v r w = o.run (D.v r x) (D.v r y))

theorem force {o : Op} {x y w : N} {a b f : R → Prop}
    (ha : D.pick a) (hb : D.pick b) (hf : D.pick f)
    (h : ∀ r, a r → b r → f r → D.v r w = o.run (D.v r x) (D.v r y)) :
    D.G o x y w := by
  rcases D.signs o x y w with yes | no
  · exact yes
  · let neg := fun r => ¬ D.v r w = o.run (D.v r x) (D.v r y)
    obtain ⟨r, hr⟩ := D.joint [a,b,f,neg] (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hf
      · exact no)
    exact False.elim ((hr neg (by simp))
      (h r (hr a (by simp)) (hr b (by simp)) (hr f (by simp))))

theorem total (T : Tests C J)
    (tasks : ∀ o x, Task T D.z D.S (fun y => ∃ w, D.G o x y w)) :
    ∀ o x y, ∃ w, D.G o x y w := by
  have aux (o : Op) (x : N)
      (recStep : ∀ i j w, D.S i j → D.G o x i w → ∃ u, D.G o x j u) :
      ∀ y, ∃ w, D.G o x y w := by
    refine induce (tasks o x) ?_ ?_
    · obtain ⟨one, ho⟩ := D.successor D.z
      cases o with
      | add =>
        exact ⟨x, D.force ho ho ho (by
          intro r _ _ _
          simp [Op.run, D.zero])⟩
      | mul =>
        exact ⟨D.z, D.force ho ho ho (by
          intro r _ _ _
          simp [Op.run, D.zero])⟩
      | pow =>
        exact ⟨one, D.force ho ho ho (by
          intro r a _ _
          simpa [Op.run, D.zero] using a)⟩
    · rintro i j s ⟨w, hw⟩
      exact recStep i j w s hw
  have add (x y : N) : ∃ w, D.G .add x y w := by
    refine aux .add x ?_ y
    intro i j w s g
    obtain ⟨u, h⟩ := D.successor w
    unfold S at s
    unfold G at g
    refine ⟨u, D.force s g h ?_⟩
    intro r a b c
    simp only [Op.run] at b ⊢
    rw [a, c, b, Nat.add_succ]
  have mul (x y : N) : ∃ w, D.G .mul x y w := by
    refine aux .mul x ?_ y
    intro i j w s g
    obtain ⟨u, h⟩ := add w x
    unfold S at s
    unfold G at g h
    refine ⟨u, D.force s g h ?_⟩
    intro r a b c
    simp only [Op.run] at b c ⊢
    rw [a, c, b, Nat.mul_succ]
  intro o x y
  cases o with
  | add => exact add x y
  | mul => exact mul x y
  | pow =>
    refine aux .pow x ?_ y
    intro i j w s g
    obtain ⟨u, h⟩ := mul w x
    unfold S at s
    unfold G at g h
    refine ⟨u, D.force s g h ?_⟩
    intro r a b c
    simp only [Op.run] at b c ⊢
    rw [a, c, b, Nat.pow_succ]

end Numbers

#check induce
#check Numbers.total
#print axioms descend
#print axioms induce
#print axioms Numbers.total

end LTF.F.Short
