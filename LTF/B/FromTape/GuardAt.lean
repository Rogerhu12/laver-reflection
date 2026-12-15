import LTF.B.FromTape.GuardAlpha

/-! At the temporary t use the two fixed ZF trees only at their
original names. The checked substitution rules move their conclusions. -/
namespace LTF.B.FromTape.Change
open LTF.A.Model
open Source (equal member negS impS allS andS exS)
open Pad (Both)
open Natural (core guard localized)
variable {M : Type} [Ops M] {t a b c d : M}

def fixed (x : M) := test x (num 1) (num 2) (num 3) (num 4)

def strong (x : M) :=
  let a : M := num 3
  let b : M := num 4
  let c : M := num 5
  let d : M := num 7
  allS a (impS (allS b (impS (allS d (emptyBody b d)) (member b a)))
    (impS (allS b (impS (member b a)
      (allS c (impS (allS d (succBody b c d)) (member c a))))) (member x a)))

variable [IsPA M]

private theorem testNames (x i : M) {b b' c c' d d' : M}
    (hb : b = b') (hc : c = c') (hd : d = d') :
    test x i b c d = test x i b' c' d' := by
  cases hb
  cases hc
  cases hd
  rfl

theorem fixedCode : (guard : M) = fixed (num 0) := by
  change test (num 0 : M) (num 1) (S (num 1))
    (S (S (num 1))) (S (S (S (num 1)))) =
      test (num 0) (num 1) (num 2) (num 3) (num 4)
  have h2 : S (num 1 : M) = num 2 := (numeral 1).symm
  have h3 : S (S (num 1 : M)) = num 3 :=
    (congrArg S h2).trans (numeral 2).symm
  have h4 : S (S (S (num 1 : M))) = num 4 :=
    (congrArg S h3).trans (numeral 3).symm
  exact testNames (num 0) (num 1) h2 h3 h4

theorem strongCode : (core : M) = strong (num 0) := by
  have h : (B.ArithGraph.natural (m := 1) 0).body = X.natFm 0 := by
    change (X.natFm 0).subCA 0 0 = X.natFm 0
    rw [Fm.subCA_eq_sub (Fm.safe_self 0 _),Fm.sub_self]
  unfold core strong
  rw [h,← ZFAx.structural_num,numeral 6,numeral 5,numeral 4,numeral 3,numeral 2,numeral 1,numeral 0] <;> rfl

private theorem small (n : Nat) : lt (num n : M) (num (n+1)) := by
  exact num_lt.mpr (Nat.lt_succ_self _)

private theorem between (e : lt (num 7) t) (n : Nat) (hn : 1 ≤ n) (le : n ≤ 7) :
    avoid (num n) (num 0) t := by
  refine ⟨Ne.symm (diff (num_lt.mpr hn)),?_⟩
  by_cases eq : n = 7
  · subst n
    exact diff e
  exact diff (lt_trans (num_lt.mpr (by omega : n < 7)) e)

private theorem pos (e : lt (num 7) t) : num 0 ≠ t := by
  exact diff (lt_trans (num_lt.mpr (by decide : 0 < 7)) e)

private theorem strongShift (e : lt (num 7) t) : Shift (num 0) t core (strong t) := by
  rw [strongCode]
  have p := between e 3 (by decide) (by decide)
  have q := between e 4 (by decide) (by decide)
  have r := between e 5 (by decide) (by decide)
  have s := between e 7 (by decide) (by decide)
  have start := Shift.all q.1 q.2 ((Shift.all s.1 s.2 (Shift.mem s.keep q.keep).neg).imp
    (Shift.mem q.keep p.keep))
  have jump := (Shift.mem s.keep r.keep).equiv
    ((Shift.mem s.keep q.keep).disj (Shift.eqF s.keep q.keep))
  have second := Shift.all q.1 q.2 ((Shift.mem q.keep p.keep).imp
    (Shift.all r.1 r.2 ((Shift.all s.1 s.2 jump).imp (Shift.mem r.keep p.keep))))
  exact Shift.all p.1 p.2
    (start.imp (second.imp (Shift.mem (Name.here (pos e)) p.keep)))

private theorem fixedShift (e : lt (num 7) t) : Shift (num 0) t guard (fixed t) := by
  rw [fixedCode]
  exact changeTest (Name.here (pos e))
    (between e 1 (by decide) (by decide)) (between e 2 (by decide) (by decide))
    (between e 3 (by decide) (by decide)) (between e 4 (by decide) (by decide))

private theorem leave (h : Shift (num 0) t guard a) :
    Implies (localized t) a := by
  have r := h.rename
  have e := Syntax.eqF (num 0) t
  have s := Natural.equivalent (M := M)
  have m := s.1.2.1
  have wa := h.dst.1
  have z := Syntax.imp e (Syntax.imp h.src.1 wa)
  have p := Prov.ax (Logical.replaceRule (WellFormed.fromForm h.src.1) r.1 r.2) z
  have base : Implies (equal (num 0) t) (impS guard a) := ⟨e,(children z).2,p⟩
  have q : Implies (equal (num 0) t) (impS core a) :=
    Implies.trans base (Implies.imp s.2 (Implies.refl wa))
  have w := Syntax.conj e m
  have u : Local [negS a] (impS (equal (num 0) t) (negS core)) := by
    have r : Local [equal (num 0) t,negS a] (impS core a) :=
      .mp (.leaf (Syntax.imp e q.2.1) q.2.2) (.hyp e)
    exact Local.discharge e (.mp (Local.turn m wa r) (.weak _ (.hyp (Syntax.neg wa))))
  have j : Implies (negS a) (negS (andS (equal (num 0) t) core)) :=
    ⟨Syntax.neg wa,Syntax.neg w,(Local.discharge (Syntax.neg wa)
      (.mp (Local.dni u.form) u)).closed⟩
  exact (j.bindAfter h.neg.fresh).neg.trans (Implies.dne wa)

theorem compareFixed (e : lt (num 7) t) : Both (fixed t) (localized t) := by
  have f := fixedShift e
  have g := strongShift e
  have m : Name (num 0) t t t := Name.keep (Ne.symm (pos e))
  have r := ((Shift.eqF (Name.here (pos e)) m).conj g).neg
  exact ⟨Natural.atTemporary (k := strong t) ⟨f.dst.1,g.dst.1,(f.imp g).rename,r.rename⟩,
    leave f⟩

theorem compareGuard (e : lt (num 7) t) (h : lt (S (S (S a))) t) :
    Both (Translate.Graph.natZ t a) (localized t) := by
  have lt4 := lt_trans (small (M := M) 4) (lt_trans (small 5) (lt_trans (small 6) e))
  have norm := normalize (small 1) (small 2) (small 3) lt4
  have rev : Both (Translate.Graph.natZ t (S t)) (fixed t) := ⟨norm.2,norm.1⟩
  exact chain (uniform h) (chain rev (compareFixed e))

#check compareGuard
#print axioms compareGuard
end LTF.B.FromTape.Change
