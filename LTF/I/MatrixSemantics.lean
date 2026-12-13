import LTF.I.ValueSemantics

namespace LTF.I.Translate.Copy
open B.Fm
universe u
variable {U : Type u} {C : Copy U} {a b d k p q : Nat}

theorem atom (tag : Nat) (mk : A.Tm d → A.Tm d → A.Bd d)
    (R : Nat → Nat → B.Fm)
    (code : ∀ t u, (mk t u).code = raw tag t.code u.code)
    (ok : ∀ (s : Nat → U) (t u : A.Tm d) (η : A.Env d),
      s (d+3) = C.ν (t.eval η) → s (d+1+3) = C.ν (u.eval η) →
      (Holds C.mem s (R (d+3) (d+1+3)) ↔ (mk t u).eval η))
    (left : C.Value a d (d+2) (d+3) p) (right : C.Value b d (d+2) (d+1+3) q) :
    C.Matrix (raw tag a b) d (twoCode d p q (R (d+3) (d+1+3)).code) := by
  obtain ⟨t,P,rfl,rfl,hp⟩ := left
  obtain ⟨u,Q,rfl,rfl,hq⟩ := right
  let r := R (d+3) (d+1+3)
  refine ⟨mk t u,twoFm d P Q r,code t u,rfl,?_⟩
  intro η s hs
  rw [twoSat hp hq r η s hs (Nat.le_refl d)]
  apply ok
  · simp [puts,setAt,show d+3 ≠ d+1+3 by omega]
  · exact if_pos rfl

theorem equality (l : C.Value a d (d+2) (d+3) p) (r : C.Value b d (d+2) (d+1+3) q) :
    C.Matrix (raw 6 a b) d (twoCode d p q (B.Fm.eq (d+3) (d+1+3)).code) := by
  refine atom 6 A.Bd.eq B.Fm.eq (fun _ _ => rfl) ?_ l r
  intro s t u η ht hu
  rw [Holds,ht,hu,A.Bd.eval]
  exact ⟨C.inject,congrArg C.ν⟩

theorem less (l : C.Value a d (d+2) (d+3) p) (r : C.Value b d (d+2) (d+1+3) q) :
    C.Matrix (raw 7 a b) d (twoCode d p q (B.Fm.mem (d+3) (d+1+3)).code) := by
  refine atom 7 A.Bd.lt B.Fm.mem (fun _ _ => rfl) ?_ l r
  intro s t u η ht hu
  rw [Holds,ht,hu,C.order,A.Bd.eval]

theorem imply (l : C.Matrix a d p) (r : C.Matrix b d q) :
    C.Matrix (raw 8 a b) d (B.node 3 [p,q]) := by
  obtain ⟨t,P,rfl,rfl,hp⟩ := l
  obtain ⟨u,Q,rfl,rfl,hq⟩ := r
  refine ⟨.imp t u,.imp P Q,rfl,rfl,?_⟩
  intro η s hs
  exact imp_congr (hp η s hs) (hq η s hs)

def conjCode (p q : Nat) := B.node 2 [B.node 3 [p,B.node 2 [q]]]
def exCode (i p : Nat) := B.node 2 [B.node 4 [i,B.node 2 [p]]]

theorem conjoin (l : C.Matrix a d p) (r : C.Matrix b d q) :
    C.Matrix (raw 9 a b) d (conjCode p q) := by
  obtain ⟨t,P,rfl,rfl,hp⟩ := l
  obtain ⟨u,Q,rfl,rfl,hq⟩ := r
  refine ⟨.conj t u,both P Q,rfl,rfl,?_⟩
  intro η s hs
  exact (C.andSat s P Q).trans (and_congr (hp η s hs) (hq η s hs))

theorem absurdity (C : Copy U) (d : Nat) :
    C.Matrix (raw 10 0 0) d (B.Fm.neg (.all 0 (.eq 0 0))).code := by
  refine ⟨.bot,.neg (.all 0 (.eq 0 0)),rfl,rfl,?_⟩
  intro η s _
  exact ⟨fun h => h (fun _ => rfl),False.elim⟩

def guardFm (d : Nat) := both (number (d+3)) (.mem (d+3) (d+1+3))

theorem guardSat (C : Copy U) (s : Nat → U) (d v : Nat) (x : U) :
    Holds C.mem (puts s d x (C.ν v)) (guardFm d) ↔ ∃ n, x = C.ν n ∧ n < v := by
  have hx : puts s d x (C.ν v) (d+3) = x := by
    simp [puts,setAt,show d+3 ≠ d+1+3 by omega]
  have hy : puts s d x (C.ν v) (d+1+3) = C.ν v := if_pos rfl
  rw [guardFm,C.andSat,C.numberSat,Holds,hx,hy]
  constructor
  · rintro ⟨⟨n,rfl⟩,h⟩
    exact ⟨n,rfl,(C.order ..).mp h⟩
  · rintro ⟨n,rfl,h⟩
    exact ⟨⟨n,rfl⟩,(C.order ..).mpr h⟩

def extendBound (s : Nat → U) (d : Nat) (y x : U) :=
  setAt (setAt s (d+1+3) y) (d+3) x

theorem guardAt (C : Copy U) (s : Nat → U) (d v : Nat) (x : U) :
    Holds C.mem (extendBound s d (C.ν v) x) (guardFm d) ↔ ∃ n, x = C.ν n ∧ n < v := by
  have e : extendBound s d (C.ν v) x = puts s d x (C.ν v) := by
    funext i
    by_cases h : i = d+3
    · subst i
      simp [extendBound,puts,setAt,show d+3 ≠ d+1+3 by omega]
    · simp [extendBound,puts,setAt,h]
  rw [e,C.guardSat]

theorem boundSat {t : A.Tm d} {P : B.Fm}
    (hp : ∀ (η : A.Env d) (s : Nat → U), C.Align η s → d ≤ d+2 →
      3 ≤ d+1+3 → d+1+3 < d+2+3 → (Holds C.mem s P ↔ s (d+1+3) = C.ν (t.eval η)))
    (Q : B.Fm) (η : A.Env d) (s : Nat → U) (hs : C.Align η s) :
    Holds C.mem s (someAt (d+1+3) (both P Q)) ↔
      Holds C.mem (setAt s (d+1+3) (C.ν (t.eval η))) Q := by
  have e (x : U) : Holds C.mem (setAt s (d+1+3) x) P ↔ x = C.ν (t.eval η) := by
    rw [hp η _ (C.keep hs (j := d+1) (by omega) x) (by omega) (by omega) (by omega)]
    simp [setAt]
  simp only [C.exSat,C.andSat,e,exists_eq_left]

theorem universal (l : C.Value a d (d+2) (d+1+3) p) (r : C.Matrix b (d+1) q) :
    C.Matrix (raw 11 a b) d (exCode (d+1+3)
      (conjCode p (B.node 4 [d+3,B.node 3 [(guardFm d).code,q]]))) := by
  obtain ⟨t,P,rfl,rfl,hp⟩ := l
  obtain ⟨u,Q,rfl,rfl,hq⟩ := r
  let R := B.Fm.all (d+3) (.imp (guardFm d) Q)
  refine ⟨.all t u,someAt (d+1+3) (both P R),rfl,rfl,?_⟩
  intro η s hs
  rw [boundSat hp R η s hs]
  let y := C.ν (t.eval η)
  have h := C.keep hs (j := d+1) (by omega) y
  change (∀ x, Holds C.mem (extendBound s d y x) (guardFm d) →
    Holds C.mem (extendBound s d y x) Q) ↔ _
  rw [A.Bd.eval]
  constructor
  · intro allx n hn
    exact (hq _ _ (C.push h n)).mp (allx _ ((C.guardAt s d (t.eval η) _).mpr ⟨n,rfl,hn⟩))
  · intro alln x hx
    obtain ⟨n,rfl,hn⟩ := (C.guardAt s d (t.eval η) x).mp hx
    exact (hq _ _ (C.push h n)).mpr (alln n hn)

theorem existential (l : C.Value a d (d+2) (d+1+3) p) (r : C.Matrix b (d+1) q) :
    C.Matrix (raw 12 a b) d (exCode (d+1+3)
      (conjCode p (exCode (d+3) (conjCode (guardFm d).code q)))) := by
  obtain ⟨t,P,rfl,rfl,hp⟩ := l
  obtain ⟨u,Q,rfl,rfl,hq⟩ := r
  let R := someAt (d+3) (both (guardFm d) Q)
  refine ⟨.ex t u,someAt (d+1+3) (both P R),rfl,rfl,?_⟩
  intro η s hs
  rw [boundSat hp R η s hs]
  unfold R
  rw [C.exSat,A.Bd.eval]
  have h := C.keep hs (j := d+1) (by omega) (C.ν (t.eval η))
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hg,hb⟩ := (C.andSat ..).mp hx
    obtain ⟨n,rfl,hn⟩ := (C.guardAt s d (t.eval η) x).mp hg
    exact ⟨n,hn,(hq _ _ (C.push h n)).mp hb⟩
  · rintro ⟨n,hn,hb⟩
    exact ⟨C.ν n,(C.andSat ..).mpr ⟨(C.guardAt s d (t.eval η) _).mpr ⟨n,rfl,hn⟩,
      (hq _ _ (C.push h n)).mpr hb⟩⟩

theorem baseBlock (h : C.Matrix a d p) : C.Block 0 a d p := by
  obtain ⟨t,P,rfl,rfl,hp⟩ := h
  exact ⟨P,rfl,fun η s hs => (hp η s hs).trans (Prefix.zero t η).symm⟩

theorem nextBlock (h : C.Block k a (d+1) p) :
    C.Block (k+1) a d (exCode (d+3) (conjCode (number (d+3)).code p)) := by
  obtain ⟨P,rfl,hp⟩ := h
  refine ⟨someAt (d+3) (both (number (d+3)) P),rfl,?_⟩
  intro η s hs
  rw [C.exSat,Prefix.succ]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hg,hb⟩ := (C.andSat ..).mp hx
    obtain ⟨n,hn⟩ := (C.numberSat ..).mp hg
    simp only [setAt,↓reduceIte] at hn
    subst x
    exact ⟨n,(hp _ _ (C.push hs n)).mp hb⟩
  · rintro ⟨n,hn⟩
    refine ⟨C.ν n,(C.andSat ..).mpr ⟨(C.numberSat ..).mpr ⟨n,if_pos rfl⟩,?_⟩⟩
    exact (hp _ _ (C.push hs n)).mpr hn

theorem answer (h : C.Block k a 0 p) : C.Answer (A.Code.cons k a) p := by
  obtain ⟨P,rfl,hp⟩ := h
  refine ⟨P,rfl,fun s => (hp Fin.elim0 s ?_).trans (Prefix.closed k a)⟩
  intro i
  exact Fin.elim0 i

end LTF.I.Translate.Copy
