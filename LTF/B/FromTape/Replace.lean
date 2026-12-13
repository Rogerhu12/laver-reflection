import LTF.B.FromTape.WellFormed
import LTF.B.FromTape.Logical

/-! The substitution fold computes the output certified by row 2. The
simultaneous invariant for row 1 is essential for the rule that stops
at any subtree with no free occurrence of the name being replaced. -/
namespace LTF.B.FromTape.Replacement
open LTF.A.Model LTF.B.HeadCheck LTF.B.FromTape.Scan
open Source (equal member negS impS allS Change)
open scoped Classical

variable {M : Type} [Ops M]

private def param : Raw.A := .pair Raw.A.id.hd Raw.A.id.tl.hd
private def vx := Raw.A.id.hd.hd
private def vy := Raw.A.id.hd.tl
private def tree := Raw.A.id.tl.hd
private def lhs := tree.tl.hd
private def rhs := tree.tl.tl.hd
private def argL := Raw.A.id.tl.tl.hd
private def argR := Raw.A.id.tl.tl.tl

private def atom (k : Nat) : Raw.A := .tag k [.ite lhs vx vy lhs, .ite rhs vx vy rhs]
private def binder : Raw.A := .tag 4 [lhs, .ite lhs vx rhs argR]
private def body : Raw.A :=
  .ite tree.hd (.lit 0) (atom 0)
    (.ite tree.hd (.lit 1) (atom 1)
      (.ite tree.hd (.lit 2) (.tag 2 [argL])
        (.ite tree.hd (.lit 3) (.tag 3 [argL,argR]) binder)))

private def input (x y n g h : M) := pair (pair x y) (pair n (pair g h))

private noncomputable def select (a x y z : M) := if a = x then y else z

private def Law (x y n g h w : M) : Prop :=
  (∀ a b, n = equal a b → w = equal (select a x y a) (select b x y b)) ∧
  (∀ a b, n = member a b → w = member (select a x y a) (select b x y b)) ∧
  (∀ a, n = negS a → w = negS g) ∧
  (∀ a b, n = impS a b → w = impS g h) ∧
  (∀ i a, n = allS i a → w = allS i (select i x a h))

variable [IsPA M] {x y n g h w : M}

private theorem pick {a b c d : Raw.A} {z i j u v : M} (ha : Runs a z i)
    (hb : Runs b z j) (hc : Runs c z u) (hd : Runs d z v) :
    Runs (.ite a b c d) z (select i j u v) := by
  by_cases e : i = j
  · subst j
    rw [select, if_pos rfl]
    exact ifPos ha hb hc
  · rw [select, if_neg e]
    exact ifNeg ha hb e hd

private theorem neq {i j : Nat} (e : i ≠ j) : (num i : M) ≠ num j :=
  fun h => e (num_inj.mp h)

private theorem treerun (x y n g h : M) : Runs tree (input x y n g h) n :=
  hdRun (tlRun (idRun (input x y n g h)))

private theorem leftRun (x y n g h : M) : Runs argL (input x y n g h) g :=
  hdRun (tlRun (tlRun (idRun (input x y n g h))))

private theorem rightRun (x y n g h : M) : Runs argR (input x y n g h) h :=
  tlRun (tlRun (tlRun (idRun (input x y n g h))))

private theorem vxrun (x y n g h : M) : Runs vx (input x y n g h) x :=
  hdRun (hdRun (idRun (input x y n g h)))

private theorem vyrun (x y n g h : M) : Runs vy (input x y n g h) y :=
  tlRun (hdRun (idRun (input x y n g h)))

private theorem atomRun (k : Nat) (x y a b g h : M) :
    Runs (atom k) (input x y (H.pack k [a,b]) g h)
      (H.pack k [select a x y a,select b x y b]) := by
  have r := treerun x y (H.pack k [a,b]) g h
  have ra := hdRun (tlRun r)
  have rb := hdRun (tlRun (tlRun r))
  have rx := vxrun x y (H.pack k [a,b]) g h
  have ry := vyrun x y (H.pack k [a,b]) g h
  exact Logical.two k (pick ra rx ry ra) (pick rb rx ry rb)

private theorem run0 (x y a b g h : M) :
    Runs body (input x y (equal a b) g h) (equal (select a x y a) (select b x y b)) := by
  have t : Runs tree.hd (input x y (equal a b) g h) (num 0) :=
    hdRun (treerun x y (equal a b) g h)
  exact ifPos t (litRun 0 _) (atomRun 0 x y a b g h)

private theorem run1 (x y a b g h : M) :
    Runs body (input x y (member a b) g h) (member (select a x y a) (select b x y b)) := by
  have t : Runs tree.hd (input x y (member a b) g h) (num 1) :=
    hdRun (treerun x y (member a b) g h)
  exact ifNeg t (litRun 0 _) (neq (by decide : 1 ≠ 0))
    (ifPos t (litRun 1 _) (atomRun 1 x y a b g h))

private theorem run2 (x y a g h : M) :
    Runs body (input x y (negS a) g h) (negS g) := by
  have t : Runs tree.hd (input x y (negS a) g h) (num 2) :=
    hdRun (treerun x y (negS a) g h)
  exact ifNeg t (litRun 0 _) (neq (by decide : 2 ≠ 0))
    (ifNeg t (litRun 1 _) (neq (by decide : 2 ≠ 1))
      (ifPos t (litRun 2 _) (Logical.one 2 (leftRun x y (negS a) g h))))

private theorem run3 (x y a b g h : M) :
    Runs body (input x y (impS a b) g h) (impS g h) := by
  have t : Runs tree.hd (input x y (impS a b) g h) (num 3) :=
    hdRun (treerun x y (impS a b) g h)
  exact ifNeg t (litRun 0 _) (neq (by decide : 3 ≠ 0))
    (ifNeg t (litRun 1 _) (neq (by decide : 3 ≠ 1))
      (ifNeg t (litRun 2 _) (neq (by decide : 3 ≠ 2))
        (ifPos t (litRun 3 _) (Logical.two 3
          (leftRun x y (impS a b) g h) (rightRun x y (impS a b) g h)))))

private theorem run4 (x y i a g h : M) :
    Runs body (input x y (allS i a) g h) (allS i (select i x a h)) := by
  have r := treerun x y (allS i a) g h
  have t : Runs tree.hd (input x y (allS i a) g h) (num 4) := hdRun r
  have ra := hdRun (tlRun r)
  have rb := hdRun (tlRun (tlRun r))
  have rx := vxrun x y (allS i a) g h
  have rh := rightRun x y (allS i a) g h
  exact ifNeg t (litRun 0 _) (neq (by decide : 4 ≠ 0))
    (ifNeg t (litRun 1 _) (neq (by decide : 4 ≠ 1))
      (ifNeg t (litRun 2 _) (neq (by decide : 4 ≠ 2))
        (ifNeg t (litRun 3 _) (neq (by decide : 4 ≠ 3))
          (Logical.two 4 ra (pick ra rx rb rh)))))

private theorem pair_eq {a b c d : M} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj, by rintro ⟨rfl,rfl⟩; rfl⟩

private theorem output (x y n g h : M) :
    ∃ w, Runs body (input x y n g h) w ∧ Law x y n g h w := by
  by_cases h0 : ∃ a b, n = equal a b
  · obtain ⟨a,b,rfl⟩ := h0
    refine ⟨_,run0 x y a b g h,?_⟩
    simp [Law, equal, member, negS, impS, allS, H.pack, pair_eq, num_inj, and_imp] <;> grind
  by_cases h1 : ∃ a b, n = member a b
  · obtain ⟨a,b,rfl⟩ := h1
    refine ⟨_,run1 x y a b g h,?_⟩
    simp [Law, equal, member, negS, impS, allS, H.pack, pair_eq, num_inj, and_imp] <;> grind
  by_cases h2 : ∃ a, n = negS a
  · obtain ⟨a,rfl⟩ := h2
    refine ⟨_,run2 x y a g h,?_⟩
    simp [Law, equal, member, negS, impS, allS, H.pack, pair_eq, num_inj, and_imp] <;> grind
  by_cases h3 : ∃ a b, n = impS a b
  · obtain ⟨a,b,rfl⟩ := h3
    refine ⟨_,run3 x y a b g h,?_⟩
    simp [Law, equal, member, negS, impS, allS, H.pack, pair_eq, num_inj, and_imp] <;> grind
  by_cases h4 : ∃ a b, n = allS a b
  · obtain ⟨a,b,rfl⟩ := h4
    refine ⟨_,run4 x y a b g h,?_⟩
    simp [Law, equal, member, negS, impS, allS, H.pack, pair_eq, num_inj, and_imp] <;> grind
  obtain ⟨w,r⟩ := total body (input x y n g h)
  exact ⟨w,r,fun a b e => False.elim (h0 ⟨a,b,e⟩),fun a b e => False.elim (h1 ⟨a,b,e⟩),
    fun a e => False.elim (h2 ⟨a,e⟩),fun a b e => False.elim (h3 ⟨a,b,e⟩),
    fun i a e => False.elim (h4 ⟨i,a,e⟩)⟩

private def Good (B c l x y n w : M) :=
  (H.Seen B c l 1 [n,x] → w = n) ∧ (∀ q, H.Seen B c l 2 [n,x,y,q] → w = q)

variable {B c l u v : M}

private theorem good_def (B c l x y : M) : Definable₂ (Good B c l x y) := by
  have dd := H.digit_def B c
  change Definable₂ (fun n w =>
    ((∃ j, lt j l ∧ H.Digit B c j (pair (num 1) (pair n (pair x (num 0))))) → w = n) ∧
    (∀ q, (∃ j, lt j l ∧ H.Digit B c j
      (pair (num 2) (pair n (pair x (pair y (pair q (num 0))))))) → w = q))
  unfold Definable₂ pair S
  definable

private theorem initial (ok : Source.Checked B c l) (x y : M) :
    Good B c l x y (num 0) (num 0) := by
  refine ⟨fun _ => rfl,?_⟩
  intro q hh
  obtain ⟨i,_,e⟩ := ok.replace hh
  rcases e with ⟨_,eq⟩ | ⟨_,_,_,_,_,_,⟨eq,_⟩|⟨eq,_⟩⟩ |
      ⟨_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩
  · exact eq.symm
  all_goals exact False.elim (nonzero _ _ eq.symm)

private theorem onAbsent (ok : Source.Checked B c l) (f : Fold.Fields n u v)
    (hg : Good B c l x y u g) (hh : Good B c l x y v h)
    (e : Law x y n g h w) (hn : H.Seen B c l 1 [n,x]) : w = n := by
  obtain ⟨j,hj,r⟩ := ok.absent hn
  rcases r with ⟨a,b,r,ha,hb⟩ | ⟨a,r,ha⟩ | ⟨a,b,r,ha,hb⟩ | ⟨i,a,r,ha⟩
  · rcases r with ra|ra
    · rw [e.1 a b ra,ra]
      simp [select,ha,hb]
    · rw [e.2.1 a b ra,ra]
      simp [select,ha,hb]
  · have h1 : u = a := f.1 _ _ _ r
    subst u
    exact (e.2.2.1 a r).trans ((congrArg negS (hg.1 (Source.earlier hj ha))).trans r.symm)
  · have h1 : u = a := f.1 _ _ _ r
    have h2 : v = b := f.2 _ _ _ _ r
    subst u
    subst v
    rw [e.2.2.2.1 a b r, hg.1 (Source.earlier hj ha), hh.1 (Source.earlier hj hb), r]
  · have h2 : v = a := f.2 _ _ _ _ r
    subst v
    rw [e.2.2.2.2 i a r, r]
    rcases ha with hi | ha
    · simp [select,hi]
    · rw [hh.1 (Source.earlier hj ha)]
      simp [select]

private theorem select_change {i a : M} (h : Change x y i a) : select i x y i = a := by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> simp [select,h]

private theorem algebra (ok : Source.Checked B c l) (x y : M) :
    Fold.AlgebraP body (pair x y) (Good B c l x y) := by
  intro n u v _ f g h hg hh
  obtain ⟨w,r,e⟩ := output x y n g h
  have unchanged := onAbsent ok f hg hh e
  refine ⟨w,r,unchanged,?_⟩
  intro q hq
  obtain ⟨j,hj,d⟩ := ok.replace hq
  rcases d with ⟨ha,rfl⟩ | ⟨a,b,p,t,ha,hb,⟨ra,rb⟩|⟨ra,rb⟩⟩ |
      ⟨a,b,ra,rb,ha⟩ | ⟨a,b,c',d',ra,rb,ha,hb⟩ | ⟨i,a,b,ra,rb,hi,_,ha⟩
  · exact unchanged (Source.earlier hj ha)
  · rw [e.1 a b ra, select_change ha, select_change hb, rb]
  · rw [e.2.1 a b ra, select_change ha, select_change hb, rb]
  · have h1 : u = a := f.1 _ _ _ ra
    subst u
    rw [e.2.2.1 a ra, hg.2 b (Source.earlier hj ha), rb]
  · have h1 : u = a := f.1 _ _ _ ra
    have h2 : v = b := f.2 _ _ _ _ ra
    subst u
    subst v
    rw [e.2.2.2.1 a b ra, hg.2 c' (Source.earlier hj ha),
      hh.2 d' (Source.earlier hj hb), rb]
  · have h2 : v = a := f.2 _ _ _ _ ra
    subst v
    rw [e.2.2.2.2 i a ra, select, if_neg hi, hh.2 b (Source.earlier hj ha), rb]

/-- The output is determined by a successful substitution certificate,
including when that certificate stops at a whole absent subtree. -/
theorem certified {a : M} (ok : Source.Checked B c l)
    (h : H.Seen B c l 2 [a,x,y,u]) : Runs Raw.subst (pair x (pair y a)) u := by
  have d := idRun (pair x (pair y a))
  have p : Runs param (pair x (pair y a)) (pair x y) :=
    pairRun (hdRun d) (hdRun (tlRun d))
  obtain ⟨w,r,e⟩ := Fold.evaluateP (good_def B c l x y) (initial ok x y)
    (algebra ok x y) p (tlRun (tlRun d))
  rw [← e.2 u h]
  exact r

theorem sub {a : M} (ok : Source.Checked B c l)
    (_ha : WellFormed.Known B c l a) (h : H.Seen B c l 2 [a,x,y,u]) :
    Runs Raw.subst (pair x (pair y a)) u :=
  certified ok h


/-- Definable graph of substitution. A binder of the substituted
name keeps its entire subtree. Every other binder recurses. -/
def Next (x y : M) (R : M → M → Prop) (n q : M) :=
  (∃ i j u v, Change x y i u ∧ Change x y j v ∧
    ((n = equal i j ∧ q = equal u v) ∨ (n = member i j ∧ q = member u v))) ∨
  (∃ a b, n = negS a ∧ q = negS b ∧ R a b) ∨
  (∃ a b c d, n = impS a b ∧ q = impS c d ∧ R a c ∧ R b d) ∨
  (∃ i a b, n = allS i a ∧ q = allS i b ∧ ((i = x ∧ b = a) ∨ (i ≠ x ∧ R a b)))

structure Graph (x y : M) (R : M → M → Prop) : Prop where
  defn : Definable₂ R
  row : ∀ {n q}, R n q → Next x y R n q

variable {R : M → M → Prop}

private def Output (R : M → M → Prop) (n w : M) := ∀ q, R n q → w = q

private theorem origin (ok : Graph x y R) : Output R (num 0) (num 0) := by
  intro q h
  rcases ok.row h with ⟨_,_,_,_,_,_,⟨e,_⟩|⟨e,_⟩⟩ | ⟨_,_,e,_⟩ |
    ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩
  all_goals exact (nonzero _ _ e.symm).elim

private theorem closeGraph (ok : Graph x y R) :
    Fold.AlgebraP body (pair x y) (Output R) := by
  intro n u v _ f g h hg hh
  obtain ⟨w,r,e⟩ := output x y n g h
  refine ⟨w,r,?_⟩
  intro q hq
  rcases ok.row hq with ⟨a,b,p,t,ha,hb,⟨ra,rb⟩|⟨ra,rb⟩⟩ |
      ⟨a,b,ra,rb,ha⟩ | ⟨a,b,c',d',ra,rb,ha,hb⟩ | ⟨i,a,b,ra,rb,stop⟩
  · rw [e.1 a b ra, select_change ha, select_change hb, rb]
  · rw [e.2.1 a b ra, select_change ha, select_change hb, rb]
  · have h1 : u = a := f.1 _ _ _ ra
    subst u
    rw [e.2.2.1 a ra,hg b ha,rb]
  · have h1 : u = a := f.1 _ _ _ ra
    have h2 : v = b := f.2 _ _ _ _ ra
    subst u v
    rw [e.2.2.2.1 a b ra,hg c' ha,hh d' hb,rb]
  · have h2 : v = a := f.2 _ _ _ _ ra
    subst v
    rw [e.2.2.2.2 i a ra,select,rb]
    rcases stop with ⟨hi,rfl⟩|⟨hi,hb⟩
    · rw [if_pos hi]
    · rw [if_neg hi,hh b hb]

theorem Graph.run (ok : Graph x y R) {a b : M} (h : R a b) :
    Runs Raw.subst (pair x (pair y a)) b := by
  have dp : Definable₂ (Output R) := by
    have hd := ok.defn
    unfold Definable₂ Output
    definable
  have d := idRun (pair x (pair y a))
  have p : Runs param (pair x (pair y a)) (pair x y) :=
    pairRun (hdRun d) (hdRun (tlRun d))
  obtain ⟨w,r,e⟩ := Fold.evaluateP dp (origin ok) (closeGraph ok) p (tlRun (tlRun d))
  rw [← e b h]
  exact r

end LTF.B.FromTape.Replacement
