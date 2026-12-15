import LTF.B.FromTape.Pad

/-! Give the actual span program a padded argument. Its output is
exactly the bound in the source row even when the bound is redundant.
This avoids substituting variable names through a nonstandard matrix. -/
namespace LTF.B.FromTape.Pad
open LTF.A.Model HeadCheck Scan
open Source (equal member negS impS allS)
variable {M : Type} [Ops M] {B c l n h x a b u v g t : M}

private def mx (p q : Raw.A) := Raw.A.add p (.sub q p)
private def stage : Raw.A :=
  let n := Raw.A.id.hd
  let i := n.tl.hd
  let j := n.tl.tl.hd
  let p := Raw.A.id.tl.hd
  let q := Raw.A.id.tl.tl
  let atom := Raw.A.add (mx i j) (.lit 1)
  Raw.A.ite n.hd (.lit 0) atom (.ite n.hd (.lit 1) atom
    (.ite n.hd (.lit 2) p (.ite n.hd (.lit 3) (mx p q) (mx (.add i (.lit 1)) q))))

private def Good (B c l x a n w : M) : Prop :=
  (H.Seen B c l 0 [n,S x] → le w (S x)) ∧
  (n = equal x x → w = S x) ∧ (n = matrix x a → w = S x)

private theorem good_def (B c l x a : M) : Definable₂ (Good B c l x a) := by
  have dd := H.digit_def B c
  unfold Definable₂ Good H.Seen H.pack
  simp only [List.foldr]
  unfold pair S le
  definable

variable [IsPA M]

private theorem nonempty (ok : Source.Checked B c l)
    (ha : H.Seen B c l 0 [a,h]) : h ≠ num 0 := by
  let P : M → Prop := fun r => ∀ p i : M, r = H.pack 0 [p,i] → i ≠ num 0
  have dp : Definable P := by
    unfold Definable P H.pack
    simp only [List.foldr]
    unfold pair S
    definable
  suffices r : P (H.pack 0 [a,h]) from r a h rfl
  refine ok.induct dp ?_ ha
  intro R r row ih p i eq
  subst r
  rcases row.wf with ⟨j,_,_,hj,_⟩ | ⟨q,_,hq⟩ | ⟨q,_,_,hq,_⟩ | ⟨j,_,_,hj,_⟩
  · rintro rfl
    exact not_lt_zero _ hj
  · exact ih _ _ hq q i rfl
  · exact ih _ _ hq q i rfl
  · rintro rfl
    exact not_lt_zero _ hj

private theorem diff (i j : Nat) (e : i ≠ j) : (num i : M) ≠ num j :=
  fun f => e (num_inj.mp f)

private theorem high {p q : Raw.A} (hp : Runs p n a) (hq : Runs q n b) (e : le b a) :
    Runs (mx p q) n a := by
  have d := addRun hp (subZero hq hp (witness e))
  rw [add_zero] at d
  exact d

private theorem choice {p q : Raw.A} (hp : Runs p n a) (hq : Runs q n b) :
    ∃ w, Runs (mx p q) n w ∧ (w = a ∨ w = b) := by
  by_cases h : lt a b
  · obtain ⟨r,e⟩ := witness (le_of_lt h)
    have d := addRun hp (subRun (y := r) hq hp (by rw [add_comm,← e]))
    rw [← e] at d
    exact ⟨b,d,.inr rfl⟩
  exact ⟨a,high hp hq (le_of_not_lt h),.inl rfl⟩

private theorem bounded {p q : Raw.A} (hp : Runs p n a) (hq : Runs q n b)
    (ha : le a h) (hb : le b h) : ∃ w, Runs (mx p q) n w ∧ le w h := by
  obtain ⟨w,run,e|e⟩ := choice hp hq
  · exact ⟨w,run,e.symm ▸ ha⟩
  · exact ⟨w,run,e.symm ▸ hb⟩

private theorem atom {i j k : M} (d : Source.IsAtom n i j) (hi : lt i k) (hj : lt j k)
    (g t : M) : ∃ w, Runs stage (pair n (pair g t)) w ∧ le w k := by
  rcases d with rfl|rfl
  · have r := hdRun (idRun (pair (equal i j) (pair g t)))
    have z := tlRun r
    obtain ⟨w,act,e⟩ := choice (hdRun z) (hdRun (tlRun z))
    refine ⟨S w,ifPos (hdRun r) (litRun 0 _) (addRun act (litRun 1 _)),?_⟩
    rcases e with rfl|rfl
    · exact succ_le_of_lt hi
    · exact succ_le_of_lt hj
  · have r := hdRun (idRun (pair (member i j) (pair g t)))
    have z := tlRun r
    obtain ⟨w,act,e⟩ := choice (hdRun z) (hdRun (tlRun z))
    refine ⟨S w,ifNeg (hdRun r) (litRun 0 _) (diff 1 0 (by decide))
      (ifPos (hdRun r) (litRun 1 _) (addRun act (litRun 1 _))),?_⟩
    rcases e with rfl|rfl
    · exact succ_le_of_lt hi
    · exact succ_le_of_lt hj

private theorem atPad (x g t : M) :
    Runs stage (pair (equal x x) (pair g t)) (S x) := by
  have r := hdRun (idRun (pair (equal x x) (pair g t)))
  have z := tlRun r
  exact ifPos (hdRun r) (litRun 0 _)
    (addRun (high (hdRun z) (hdRun (tlRun z)) (le_refl x)) (litRun 1 _))

private theorem atImp {w : M} (d : Runs (mx Raw.A.id.tl.hd Raw.A.id.tl.tl)
    (pair (impS a b) (pair g t)) w) :
    Runs stage (pair (impS a b) (pair g t)) w := by
  have k := hdRun (hdRun (idRun (pair (impS a b) (pair g t))))
  exact ifNeg k (litRun 0 _) (diff 3 0 (by decide))
    (ifNeg k (litRun 1 _) (diff 3 1 (by decide))
      (ifNeg k (litRun 2 _) (diff 3 2 (by decide))
        (ifPos k (litRun 3 _) d)))

private theorem underBound (ok : Source.Checked B c l) (hn : H.Seen B c l 0 [n,S x])
    (f : Fold.Fields n u v) (pg : Good B c l x a u g) (pt : Good B c l x a v t) :
    ∃ w, Runs stage (pair n (pair g t)) w ∧ le w (S x) := by
  obtain ⟨i,hi,st⟩ := ok.atSeen hn
  rcases st.wf with ⟨j,k,atK,hj,hk⟩ | ⟨p,rfl,hp⟩ | ⟨p,q,rfl,hp,hq⟩ | ⟨j,p,rfl,hj,hp⟩
  · exact atom atK hj hk _ _
  · have r := idRun (pair (negS p) (pair g t))
    have k := hdRun (hdRun r)
    refine ⟨g,ifNeg k (litRun 0 _) (diff 2 0 (by decide))
      (ifNeg k (litRun 1 _) (diff 2 1 (by decide))
        (ifPos k (litRun 2 _) (hdRun (tlRun r)))),pg.1 ?_⟩
    rw [f.1 _ _ _ rfl]
    exact Source.earlier hi hp
  · have z := tlRun (idRun (pair (impS p q) (pair g t)))
    have left := pg.1 (by rw [f.1 _ _ _ rfl]; exact Source.earlier hi hp)
    have right := pt.1 (by rw [f.2 _ _ _ _ rfl]; exact Source.earlier hi hq)
    obtain ⟨w,d,e⟩ := bounded (hdRun z) (tlRun z) left right
    exact ⟨w,atImp d,e⟩
  · have r := idRun (pair (allS j p) (pair g t))
    have k := hdRun (hdRun r)
    have right := pt.1 (by rw [f.2 _ _ _ _ rfl]; exact Source.earlier hi hp)
    obtain ⟨w,d,e⟩ := bounded (addRun (hdRun (tlRun (hdRun r))) (litRun 1 _))
      (tlRun (tlRun r)) (succ_le_of_lt hj) right
    exact ⟨w,ifNeg k (litRun 0 _) (diff 4 0 (by decide))
      (ifNeg k (litRun 1 _) (diff 4 1 (by decide))
        (ifNeg k (litRun 2 _) (diff 4 2 (by decide))
          (ifNeg k (litRun 3 _) (diff 4 3 (by decide)) d))),e⟩

private theorem algebra (ok : Source.Checked B c l) (ha : H.Seen B c l 0 [a,S x]) :
    Fold.Algebra stage (Good B c l x a) := by
  intro n u v _ f g t pg pt
  by_cases e : n = equal x x
  · subst n
    exact ⟨S x,atPad x g t,fun _ => le_refl _,fun _ => rfl,fun _ => rfl⟩
  by_cases m : n = matrix x a
  · subst n
    have top := pg.2.1 (f.1 _ _ _ rfl)
    have bound := pt.1 (by rw [f.2 _ _ _ _ rfl]; exact ha)
    subst g
    have z := tlRun (idRun (pair (impS (equal x x) a) (pair (S x) t)))
    exact ⟨S x,atImp (high (hdRun z) (tlRun z) bound),
      fun _ => le_refl _,fun _ => rfl,fun _ => rfl⟩
  by_cases known : H.Seen B c l 0 [n,S x]
  · obtain ⟨w,d,bw⟩ := underBound ok known f pg pt
    exact ⟨w,d,fun _ => bw,fun i => (e i).elim,fun i => (m i).elim⟩
  obtain ⟨w,d⟩ := total stage (pair n (pair g t))
  exact ⟨w,d,fun i => (known i).elim,fun i => (e i).elim,fun i => (m i).elim⟩

theorem align (ok : Source.Checked B c l) (ha : H.Seen B c l 0 [a,h]) :
    ∃ p, Runs Raw.span p h ∧ Both p a := by
  obtain e|⟨x,rfl⟩ := zero_or_succ h
  · exact (nonempty ok ha e).elim
  have base : Good B c l x a (num 0) (num 0) :=
    ⟨fun _ => le_of_lt (zero_lt_succ _),fun e => (nonzero _ _ e.symm).elim,
      fun e => (nonzero _ _ e.symm).elim⟩
  obtain ⟨w,d,bw⟩ := Fold.evaluate (good_def B c l x a) base (algebra ok ha) (matrix x a)
  rw [bw.2.2 rfl] at d
  exact ⟨_,d,pad x (Syntax.fromTape ok ha)⟩

end LTF.B.FromTape.Pad
