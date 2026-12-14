import LTF.B.FromTape.Syntax
import LTF.B.FromTape.Replace

/-! A simultaneous substitution of a name by itself preserves a formed
formula, even when there is no row certifying this substitution. -/
namespace LTF.B.FromTape.SelfSub
open LTF.A.Model HeadCheck Scan

variable {M : Type} [Ops M] [IsPA M] {n x u v g h : M}

private def param : Raw.A := .pair Raw.A.id.hd Raw.A.id.tl.hd

private def dispatch (t a b c d e : Raw.A) :=
  Raw.A.ite t (.lit 0) a (.ite t (.lit 1) b (.ite t (.lit 2) c (.ite t (.lit 3) d e)))

private def step : Raw.A :=
  let x := Raw.A.id.hd.hd
  let y := Raw.A.id.hd.tl
  let t := Raw.A.id.tl.hd
  let a := t.tl.hd
  let b := t.tl.tl.hd
  let p := Raw.A.id.tl.tl.hd
  let q := Raw.A.id.tl.tl.tl
  let args := [Raw.A.ite a x y a, Raw.A.ite b x y b]
  dispatch t.hd (.tag 0 args) (.tag 1 args) (.tag 2 [p]) (.tag 3 [p,q])
    (.tag 4 [a,.ite a x b q])

private theorem ne (i j : Nat) (d : i ≠ j) : (num i : M) ≠ num j :=
  fun e => d (num_inj.mp e)

variable {t a b c d e : Raw.A} {z w : M}

private theorem fire0 (ht : Runs t z (num 0)) (go : Runs a z w) :
    Runs (dispatch t a b c d e) z w :=
  ifPos ht (litRun 0 _) go

private theorem fire1 (ht : Runs t z (num 1)) (go : Runs b z w) :
    Runs (dispatch t a b c d e) z w :=
  ifNeg ht (litRun 0 _) (ne 1 0 (by decide))
    (ifPos ht (litRun 1 _) go)

private theorem fire2 (ht : Runs t z (num 2)) (go : Runs c z w) :
    Runs (dispatch t a b c d e) z w :=
  ifNeg ht (litRun 0 _) (ne 2 0 (by decide))
    (ifNeg ht (litRun 1 _) (ne 2 1 (by decide))
      (ifPos ht (litRun 2 _) go))

private theorem fire3 (ht : Runs t z (num 3)) (go : Runs d z w) :
    Runs (dispatch t a b c d e) z w :=
  ifNeg ht (litRun 0 _) (ne 3 0 (by decide))
    (ifNeg ht (litRun 1 _) (ne 3 1 (by decide))
      (ifNeg ht (litRun 2 _) (ne 3 2 (by decide))
        (ifPos ht (litRun 3 _) go)))

private theorem fire4 (ht : Runs t z (num 4)) (go : Runs e z w) :
    Runs (dispatch t a b c d e) z w :=
  ifNeg ht (litRun 0 _) (ne 4 0 (by decide))
    (ifNeg ht (litRun 1 _) (ne 4 1 (by decide))
      (ifNeg ht (litRun 2 _) (ne 4 2 (by decide))
        (ifNeg ht (litRun 3 _) (ne 4 3 (by decide))
          (go))))

private theorem sameName (ha : Runs a z u) (hb : Runs b z v) (hc : Runs c z v) :
    Runs (.ite a b c a) z u := by
  by_cases eq : u = v
  · subst v
    exact ifPos ha hb hc
  · exact ifNeg ha hb eq ha

private theorem sameChild (ha : Runs a z u) (hb : Runs b z v)
    (hc : Runs c z w) (hd : Runs d z w) : Runs (.ite a b c d) z w := by
  by_cases eq : u = v
  · subst v
    exact ifPos ha hb hc
  · exact ifNeg ha hb eq hd

private def Good (n w : M) := Syntax.Formed n → w = n

private theorem rebuild (f : Fold.Fields n u v) (pg : Good u g) (ph : Good v h)
    (ok : Syntax.Formed n) (x : M) :
    Runs step (pair (pair x x) (pair n (pair g h))) n := by
  have d := idRun (pair (pair x x) (pair n (pair g h)))
  have xx := hdRun (hdRun d)
  have yy := tlRun (hdRun d)
  have node := hdRun (tlRun d)
  have kids := tlRun (tlRun d)
  dsimp only [step]
  rcases Syntax.unfolded ok with ⟨i,j,atom⟩ | ⟨p,rfl,hp⟩ |
      ⟨p,q,rfl,hp,hq⟩ | ⟨i,p,rfl,hp⟩
  · rcases atom with rfl | rfl
    · exact fire0 (hdRun node) (Logical.two 0
        (sameName (hdRun (tlRun node)) xx yy)
        (sameName (hdRun (tlRun (tlRun node))) xx yy))
    · exact fire1 (hdRun node) (Logical.two 1
        (sameName (hdRun (tlRun node)) xx yy)
        (sameName (hdRun (tlRun (tlRun node))) xx yy))
  · have eu := f.1 (num 2) p (num 0) rfl
    subst u
    have eg := pg hp
    subst g
    exact fire2 (hdRun node) (Logical.one 2 (hdRun kids))
  · have eu := f.1 (num 3) p (pair q (num 0)) rfl
    have ev := f.2 (num 3) p q (num 0) rfl
    subst u v
    have eg := pg hp
    have eh := ph hq
    subst g h
    exact fire3 (hdRun node) (Logical.two 3 (hdRun kids) (tlRun kids))
  · have ev := f.2 (num 4) i p (num 0) rfl
    subst v
    have eh := ph hp
    subst h
    have ri := hdRun (tlRun node)
    have rp := hdRun (tlRun (tlRun node))
    exact fire4 (hdRun node) (Logical.two 4 ri (sameChild ri xx rp (tlRun kids)))

private theorem algebra (x : M) : Fold.AlgebraP step (pair x x) Good := by
  intro n u v _ f g h pg ph
  by_cases ok : Syntax.Formed n
  · exact ⟨n,rebuild f pg ph ok x,fun _ => rfl⟩
  obtain ⟨w,r⟩ := total step (pair (pair x x) (pair n (pair g h)))
  exact ⟨w,r,fun h => (ok h).elim⟩

theorem sub (h : Syntax.Formed n) (x : M) : Runs Raw.subst (pair x (pair x n)) n := by
  have dp : Definable₂ (Good (M := M)) := by
    have formed := Syntax.formed_def (M := M)
    unfold Definable₂ Good
    definable
  have arg := idRun (pair x (pair x n))
  have p : Runs param (pair x (pair x n)) (pair x x) :=
    pairRun (hdRun arg) (hdRun (tlRun arg))
  obtain ⟨w,r,e⟩ := Fold.evaluateP dp (fun _ => rfl) (algebra x) p (tlRun (tlRun arg))
  have hw := e h
  subst w
  exact r

end LTF.B.FromTape.SelfSub
