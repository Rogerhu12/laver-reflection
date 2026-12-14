import LTF.SUPPLY.TranslateArithmetic
import LTF.I.InternalReading

/-!
# Positive compiler graphs at arbitrary internal names

These rules decode the actual I3 constructors. Work names and output
names remain PA-model elements. The finite set templates occur only
after the compiler's explicit localization has been read.
-/
namespace LTF.SUPPLY.TranslatePositive
open LTF.A.Model LTF.H6
open LTF.H6.History (beta)
open LTF.H6.Binders (Pos)
open LTF.H6.Assignment (Admissible Change)
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Tower (names)
open LTF.I.Translate.Internal

variable {M : Type} [Ops M] [IsPA M]
variable {a d e u x y z p q r i j v w : M}

def Input (a d e : M) :=
  Drops a d (num 0) ∧ ∀ j l, d = add j (S l) →
    ∀ x, Gets a j x → Lookup e (high l) (beta x)

def Graph (d a p z v : M) :=
  ∀ e, Input a d e → Admissible (names (num 0)) e →
    ∀ x, Lookup e z x → Pos p e → x = beta v

theorem high_ne_low (i : M) (n : Nat) (hn : n < 3) : high i ≠ (num n : M) := by
  intro eq
  have l : lt (num n : M) (high i) :=
    lt_of_lt_of_le (num_lt.mpr hn) (le_add_left i (num 3))
  rw [eq] at l
  exact lt_irrefl _ l

theorem fresh_ne (h : Fresh d j z) : z ≠ high j := by
  obtain ⟨i,rfl,_,ltij⟩ := h
  intro eq
  have same := add_right_cancel eq
  subst i
  exact lt_irrefl _ ltij

theorem fresh_more (h : Fresh d j z) : Fresh d (S j) z := by
  obtain ⟨i,eq,lo,hi⟩ := h
  exact ⟨i,eq,lo,lt_trans hi (lt_succ_self j)⟩

theorem Input.fresh (h : Input a d e) (bound : le d j)
    (change : Change e (high j) x u) : Input a d u := by
  refine ⟨h.1,?_⟩
  intro k l depth y entry
  have ld : lt l d := by
    rw [depth]
    exact lt_of_lt_of_le (lt_succ_self l) (le_add_left k (S l))
  have ne : high l ≠ high j := by
    intro eq
    have same := add_right_cancel eq
    rw [same] at ld
    exact not_lt_of_le bound ld
  exact change.2 _ ne _ (h.2 k l depth y entry)

/-- The equality inside loc copies the actual input name. -/
theorem localize (i : Nat) (ne : z ≠ num i)
    (adm : Admissible (names (num 0)) e) (hx : Lookup e z x)
    (yes : Pos (loc i z p) e) :
    ∃ u, Admissible (names (num 0)) u ∧ Change e (num i) x u ∧
      Lookup u (num i) x ∧ Pos p u := by
  obtain ⟨y,dy,u,n,body⟩ := Free.openEx yes
  obtain ⟨eq,rest⟩ := Free.splitConj body
  have copied := n.1.2 z ne x hx
  have same : y = x := Free.readEq eq n.1.1 copied
  subst y
  exact ⟨u,Assignment.preserves adm dy n.1,n.1,n.1.1,rest⟩

theorem positiveZero {e x : M}
    (adm : Admissible (names (num 0)) e) (hx : Lookup e (num 0) x)
    (yes : Pos (num (B.nm 0 0).code) e) : x = beta (num 0) := by
  obtain ⟨θ,matchE⟩ := Binders.assignmentAt adm
  have empty := (Free.Sound.soundBoth (B.nm 0 0) matchE).1 yes
  rw [B.holds_nm] at empty
  exact (Diagonal.unique hx (matchE 0)).trans (TranslateArithmetic.zeroValue empty)

theorem positiveSucc {e x y k : M}
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (num 0) x) (hy : Lookup e (num 1) y)
    (eq : x = beta k) (yes : Pos (num (B.succAt 0 1).code) e) :
    y = beta (S k) := by
  obtain ⟨θ,matchE⟩ := Binders.assignmentAt adm
  have step := (Free.Sound.soundBoth (B.succAt 0 1) matchE).1 yes
  rw [B.holds_succAt] at step
  exact (Diagonal.unique hy (matchE 1)).trans
    (TranslateArithmetic.succValue ((Diagonal.unique hx (matchE 0)).symm.trans eq) step)

theorem localizeThree (g : B.ArithGraph.Ternary) (i j k : M)
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (high i) x) (hy : Lookup e (high j) y)
    (hz : Lookup e (high k) z)
    (yes : Pos (loc 0 (high i) (loc 1 (high j)
      (loc 2 (high k) (num (g (j := 3) 0 1 2).body.code)))) e) :
    ∃ u, Admissible (names (num 0)) u ∧ Lookup u (num 0) x ∧
      Lookup u (num 1) y ∧ Lookup u (num 2) z ∧
      Pos (num (g (j := 3) 0 1 2).body.code) u := by
  obtain ⟨u,du,cu,xu,pu⟩ := localize 0 (high_ne_low i 0 (by decide)) adm hx yes
  have yu := cu.2 _ (high_ne_low j 0 (by decide)) _ hy
  have zu := cu.2 _ (high_ne_low k 0 (by decide)) _ hz
  obtain ⟨v,dv,cv,yv,pv⟩ := localize 1 (high_ne_low j 1 (by decide)) du yu pu
  have xv := cv.2 (num 0) (fun eq => Nat.zero_ne_one (num_inj.mp eq)) x xu
  have zv := cv.2 _ (high_ne_low k 1 (by decide)) _ zu
  obtain ⟨w,dw,cw,zw,pw⟩ := localize 2 (high_ne_low k 2 (by decide)) dv zv pv
  have xw := cw.2 (num 0) (fun eq => (by omega : (0 : Nat) ≠ 2) (num_inj.mp eq)) x xv
  have yw := cw.2 (num 1) (fun eq => (by omega : (1 : Nat) ≠ 2) (num_inj.mp eq)) y yv
  exact ⟨w,dw,xw,yw,zw,pw⟩

theorem twoWitness (yes : Pos (twoAt j p q r) e) :
    ∃ x y u v, names (num 0) x ∧ names (num 0) y ∧
      Choice.Next e (high j) x u ∧ Choice.Next u (high (S j)) y v ∧
      Pos p v ∧ Pos q v ∧ Pos r v := by
  obtain ⟨x,dx,u,nu,pu⟩ := Free.openEx yes
  obtain ⟨y,dy,v,nv,pv⟩ := Free.openEx pu
  obtain ⟨left,rest⟩ := Free.splitConj pv
  obtain ⟨right,last⟩ := Free.splitConj rest
  exact ⟨x,y,u,v,dx,dy,nu,nv,left,right,last⟩

theorem variableGraph {l i : M} (entry : Gets a i v) :
    Graph (add l (S i)) a (bin 0 (high l) z) z v := by
  intro e input _ x hx yes
  have depth : add l (S i) = add i (S l) := by
    rw [add_succ,add_succ,add_comm l i]
  have source := input.2 i l depth
  exact (Free.readEq yes (source v entry) hx).symm

theorem zeroGraph (hz : Fresh d j z) :
    Graph d a (emptyAt z) z (num 0) := by
  obtain ⟨i,rfl,_,_⟩ := hz
  intro e _ adm x hx yes
  obtain ⟨u,du,_,hu,pu⟩ := localize 0 (high_ne_low i 0 (by decide)) adm hx yes
  exact positiveZero du hu pu

theorem successorGraph (bound : le d j) (hz : Fresh d j z)
    (child : Graph d a p (high j) v) :
    Graph d a (succAt j z p) z (S v) := by
  obtain ⟨i,rfl,lo,hi⟩ := hz
  intro e input adm x hx yes
  obtain ⟨y,dy,u,nu,pu⟩ := Free.openEx yes
  obtain ⟨pc,step⟩ := Free.splitConj pu
  have iu := input.fresh bound nu.1
  have du := Assignment.preserves adm dy nu.1
  have ey := child u iu du y nu.1.1 pc
  have xu := nu.1.2 _ (fresh_ne ⟨i,rfl,lo,hi⟩) x hx
  obtain ⟨s,ds,cs,ys,ps⟩ := localize 0 (high_ne_low j 0 (by decide)) du nu.1.1 step
  have xs := cs.2 _ (high_ne_low i 0 (by decide)) x xu
  obtain ⟨t,dt,ct,xt,pt⟩ := localize 1 (high_ne_low i 1 (by decide)) ds xs ps
  have yt := ct.2 (num 0) (fun eq => Nat.zero_ne_one (num_inj.mp eq)) y ys
  exact positiveSucc dt yt xt ey pt

def Kernel (g : B.ArithGraph.Ternary) (f : M → M → M) :=
  ∀ e x y z v w, Admissible (names (num 0)) e →
    Lookup e (num 0) x → Lookup e (num 1) y → Lookup e (num 2) z →
    x = beta v → y = beta w →
    Pos (num (g (j := 3) 0 1 2).body.code) e → z = beta (f v w)

theorem operationGraph (g : B.ArithGraph.Ternary) (f : M → M → M)
    (kernel : Kernel g f) (bound : le d j) (hz : Fresh d j z)
    (left : Graph d a p (high j) v) (right : Graph d a q (high (S j)) w) :
    Graph d a (opAt g j z p q) z (f v w) := by
  obtain ⟨i,rfl,lo,hi⟩ := hz
  intro e input adm t ht yes
  obtain ⟨x,y,u,e',dx,dy,nu,ne,pp,pq,pg⟩ := twoWitness yes
  have inputU := input.fresh bound nu.1
  have nextBound := le_trans bound (le_of_lt (lt_succ_self j))
  have inputE := inputU.fresh nextBound ne.1
  have admU := Assignment.preserves adm dx nu.1
  have admE := Assignment.preserves admU dy ne.1
  have jNe : high j ≠ high (S j) := by
    intro eq
    have same : j = S j := add_right_cancel eq
    have bad := lt_succ_self j
    rw [← same] at bad
    exact lt_irrefl _ bad
  have lx := ne.1.2 _ jNe x nu.1.1
  have ex := left e' inputE admE x lx pp
  have ey := right e' inputE admE y ne.1.1 pq
  have tu := nu.1.2 _ (fresh_ne ⟨i,rfl,lo,hi⟩) t ht
  have te := ne.1.2 _ (fresh_ne (fresh_more ⟨i,rfl,lo,hi⟩)) t tu
  obtain ⟨s,ds,sx,sy,st,ps⟩ := localizeThree g j (S j) i admE lx ne.1.1 te pg
  exact kernel s x y t v w ds sx sy st ex ey ps

theorem additionGraph (bound : le d j) (hz : Fresh d j z)
    (left : Graph d a p (high j) v) (right : Graph d a q (high (S j)) w) :
    Graph d a (opAt B.ArithGraph.addition j z p q) z (add v w) :=
  operationGraph _ _ (fun _ _ _ _ _ _ => TranslateArithmetic.positiveAddition)
    bound hz left right

theorem multiplicationGraph (bound : le d j) (hz : Fresh d j z)
    (left : Graph d a p (high j) v) (right : Graph d a q (high (S j)) w) :
    Graph d a (opAt B.ArithGraph.multiplication j z p q) z (mul v w) :=
  operationGraph _ _ (fun _ _ _ _ _ _ => TranslateArithmetic.positiveMultiplication)
    bound hz left right

theorem exponentiationGraph (bound : le d j) (hz : Fresh d j z)
    (left : Graph d a p (high j) v) (right : Graph d a q (high (S j)) w) :
    Graph d a (opAt B.ArithGraph.exponentiation j z p q) z (pow v w) :=
  operationGraph _ _ (fun _ _ _ _ _ _ => TranslateArithmetic.positiveExponentiation)
    bound hz left right

theorem relationValues (k : Nat)
    (left : Graph d a p (high d) v) (right : Graph d a q (high (S d)) w)
    (input : Input a d e) (adm : Admissible (names (num 0)) e)
    (yes : Pos (relationAt k d p q) e) :
    ∃ u, Lookup u (high d) (beta v) ∧ Lookup u (high (S d)) (beta w) ∧
      Pos (bin k (high d) (high (S d))) u := by
  obtain ⟨x,y,u,e',dx,dy,nu,ne,pp,pq,pg⟩ := twoWitness yes
  have iu := input.fresh (le_refl d) nu.1
  have ie := iu.fresh (le_of_lt (lt_succ_self d)) ne.1
  have du := Assignment.preserves adm dx nu.1
  have de := Assignment.preserves du dy ne.1
  have dNe : high d ≠ high (S d) := by
    intro eq
    have same : d = S d := add_right_cancel eq
    have bad := lt_succ_self d
    rw [← same] at bad
    exact lt_irrefl _ bad
  have lx := ne.1.2 _ dNe x nu.1.1
  have ex := left e' ie de x lx pp
  have ey := right e' ie de y ne.1.1 pq
  exact ⟨e',ex ▸ lx,ey ▸ ne.1.1,pg⟩

theorem equalityPositive
    (left : Graph d a p (high d) v) (right : Graph d a q (high (S d)) w)
    (input : Input a d e) (adm : Admissible (names (num 0)) e)
    (yes : Pos (relationAt 0 d p q) e) : v = w := by
  obtain ⟨u,hv,hw,eq⟩ := relationValues 0 left right input adm yes
  exact (Names.ord_inj (Free.readEq eq hv hw)).2

theorem membershipPositive
    (left : Graph d a p (high d) v) (right : Graph d a q (high (S d)) w)
    (input : Input a d e) (adm : Admissible (names (num 0)) e)
    (yes : Pos (relationAt 1 d p q) e) : lt v w := by
  obtain ⟨u,hv,hw,mem⟩ := relationValues 1 left right input adm yes
  exact ((Names.comparable.mp (Free.readMem mem hv hw)).resolve_left (lt_irrefl _)).2

#print axioms variableGraph
#print axioms zeroGraph
#print axioms successorGraph
#print axioms additionGraph
#print axioms multiplicationGraph
#print axioms exponentiationGraph
#print axioms equalityPositive
#print axioms membershipPositive
end LTF.SUPPLY.TranslatePositive
