import LTF.B.FromTape.WellFormed
import LTF.B.FromTape.Logical
import LTF.B.FromTape.Fold

/-! The free-variable and safety checks on an independent proof tape.
Only the branches justified by a source row have a prescribed return
value. Other recursive calls can use totality of the scanner. -/
namespace LTF.B.FromTape.Absence
open LTF.A.Model
open LTF.B.HeadCheck LTF.B.FromTape.Scan
open LTF.B.FromTape.Source (IsAtom negS impS allS)
variable {M : Type} [Ops M] [IsPA M]
variable {B c l x y n u v g h z : M}

private def mux (k t0 t1 t2 t3 t4 : Raw.A) : Raw.A :=
  Raw.A.ite k (Raw.A.lit 0) t0
    (Raw.A.ite k (Raw.A.lit 1) t1
      (Raw.A.ite k (Raw.A.lit 2) t2 (Raw.A.ite k (Raw.A.lit 3) t3 t4)))

private theorem distinct (i j : Nat) (h : i ≠ j) : (num i : M) ≠ num j := by
  simp [num_inj, h]

omit [IsPA M] in
private theorem mux0 {a b₀ b₁ b₂ b₃ b₄ : Raw.A} (ha : Runs a x (num 0))
    (hb : Runs b₀ x y) : Runs (mux a b₀ b₁ b₂ b₃ b₄) x y :=
  ifPos ha (litRun 0 _) hb

private theorem mux1 {a b₀ b₁ b₂ b₃ b₄ : Raw.A} (ha : Runs a x (num 1))
    (hb : Runs b₁ x y) : Runs (mux a b₀ b₁ b₂ b₃ b₄) x y :=
  ifNeg ha (litRun 0 _) (distinct 1 0 (by decide))
  (ifPos ha (litRun 1 _) hb)

private theorem mux2 {a b₀ b₁ b₂ b₃ b₄ : Raw.A} (ha : Runs a x (num 2))
    (hb : Runs b₂ x y) : Runs (mux a b₀ b₁ b₂ b₃ b₄) x y :=
  ifNeg ha (litRun 0 _) (distinct 2 0 (by decide))
  (ifNeg ha (litRun 1 _) (distinct 2 1 (by decide))
  (ifPos ha (litRun 2 _) hb))

private theorem mux3 {a b₀ b₁ b₂ b₃ b₄ : Raw.A} (ha : Runs a x (num 3))
    (hb : Runs b₃ x y) : Runs (mux a b₀ b₁ b₂ b₃ b₄) x y :=
  ifNeg ha (litRun 0 _) (distinct 3 0 (by decide))
  (ifNeg ha (litRun 1 _) (distinct 3 1 (by decide))
  (ifNeg ha (litRun 2 _) (distinct 3 2 (by decide))
  (ifPos ha (litRun 3 _) hb)))

private theorem mux4 {a b₀ b₁ b₂ b₃ b₄ : Raw.A} (ha : Runs a x (num 4))
    (hb : Runs b₄ x y) : Runs (mux a b₀ b₁ b₂ b₃ b₄) x y :=
  ifNeg ha (litRun 0 _) (distinct 4 0 (by decide))
  (ifNeg ha (litRun 1 _) (distinct 4 1 (by decide))
  (ifNeg ha (litRun 2 _) (distinct 4 2 (by decide))
  (ifNeg ha (litRun 3 _) (distinct 4 3 (by decide))
  hb)))

private def freeStep : Raw.A :=
  let X := Raw.A.id.hd
  let N := Raw.A.id.tl.hd
  let a := N.tl.hd
  let b := N.tl.tl.hd
  let p := Raw.A.id.tl.tl.hd
  let q := Raw.A.id.tl.tl.tl
  let o := Raw.A.lit 0
  let t := Raw.A.lit 1
  let atom := Raw.A.ite (Raw.A.ite X a t o) t t (Raw.A.ite X b t o)
  mux N.hd atom atom p (Raw.A.ite p t t q) (Raw.A.ite (Raw.A.ite X a o t) t q o)

private def safeStep : Raw.A :=
  let X := Raw.A.id.hd.hd
  let Y := Raw.A.id.hd.tl
  let N := Raw.A.id.tl.hd
  let a := N.tl.hd
  let b := N.tl.tl.hd
  let p := Raw.A.id.tl.tl.hd
  let q := Raw.A.id.tl.tl.tl
  let o := Raw.A.lit 0
  let t := Raw.A.lit 1
  let under := Raw.A.ite a X t (Raw.A.ite a Y
    (Raw.A.ite (Raw.A.comp Raw.free (Raw.A.pair X b)) t o q) q)
  mux N.hd t t p (Raw.A.ite p t q o) under

private def Allowed (B c l x y n : M) :=
  H.Seen B c l 1 [n,x] ∨ ∃ r, H.Seen B c l 2 [n,x,y,r]

variable {A : M → Prop}

/-- The free-name fold only uses these local inversion rules.
They apply to checked rows and to high names independently. -/
structure NoFree (x : M) (A : M → Prop) : Prop where
  defn : Definable A
  row : ∀ {n}, A n →
    (∃ i j, IsAtom n i j ∧ i ≠ x ∧ j ≠ x) ∨
    (∃ a, n = negS a ∧ A a) ∨
    (∃ a b, n = impS a b ∧ A a ∧ A b) ∨
    (∃ i a, n = allS i a ∧ (i = x ∨ A a))

private def AbsentValue (A : M → Prop) (n w : M) := A n → w = num 0

private theorem freeOn (ok : NoFree x A)
    (fd : Fold.Fields n u v) (p : AbsentValue A u g) (q : AbsentValue A v h)
    (seen : A n) :
    Runs freeStep (pair x (pair n (pair g h))) (num 0) := by
  have row := ok.row seen
  have run := idRun (pair x (pair n (pair g h)))
  have xx := hdRun run
  have nn := hdRun (tlRun run)
  have rr := tlRun (tlRun run)
  dsimp only [freeStep]
  rcases row with ⟨i,j,at₀,hi,hj⟩ | ⟨a,rfl,ha⟩ | ⟨a,b,rfl,ha,hb⟩ | ⟨i,a,rfl,ha⟩
  · rcases at₀ with rfl|rfl
    · refine mux0 (hdRun nn) ?_
      exact ifNeg (ifNeg xx (hdRun (tlRun nn)) hi.symm (litRun 0 _))
        (litRun 1 _) (distinct 0 1 (by decide))
        (ifNeg xx (hdRun (tlRun (tlRun nn))) hj.symm (litRun 0 _))
    · refine mux1 (hdRun nn) ?_
      exact ifNeg (ifNeg xx (hdRun (tlRun nn)) hi.symm (litRun 0 _))
        (litRun 1 _) (distinct 0 1 (by decide))
        (ifNeg xx (hdRun (tlRun (tlRun nn))) hj.symm (litRun 0 _))
  · have eu := fd.1 (num 2) a (num 0) rfl
    subst u
    have eg := p ha
    subst g
    exact mux2 (hdRun nn) (hdRun rr)
  · have eu := fd.1 (num 3) a (pair b (num 0)) rfl
    have ev := fd.2 (num 3) a b (num 0) rfl
    subst u v
    have eg := p ha
    have eh := q hb
    subst g h
    exact mux3 (hdRun nn)
      (ifNeg (hdRun rr) (litRun 1 _) (distinct 0 1 (by decide)) (tlRun rr))
  · refine mux4 (hdRun nn) ?_
    by_cases e : x = i
    · subst i
      exact ifNeg (ifPos xx (hdRun (tlRun nn)) (litRun 0 _))
        (litRun 1 _) (distinct 0 1 (by decide)) (litRun 0 _)
    · have ev := fd.2 (num 4) i a (num 0) rfl
      subst v
      have eh := q (ha.resolve_left (fun hi => e hi.symm))
      subst h
      exact ifPos (ifNeg xx (hdRun (tlRun nn)) e (litRun 1 _))
        (litRun 1 _) (tlRun rr)

private theorem foldFree (ok : NoFree x A) :
    Fold.AlgebraP freeStep x (AbsentValue A) := by
  intro n u v _ fd g h p q
  by_cases s : A n
  · exact ⟨num 0,freeOn ok fd p q s,fun _ => rfl⟩
  obtain ⟨w,hw⟩ := total freeStep (pair x (pair n (pair g h)))
  exact ⟨w,hw,fun t => (s t).elim⟩

theorem noFree (ok : NoFree x A) {a : M}
    (h : A a) : Runs Raw.free (pair x a) (num 0) := by
  have dp : Definable₂ (AbsentValue A) := by
    have hd := ok.defn
    unfold Definable₂ AbsentValue
    definable
  have r := idRun (pair x a)
  obtain ⟨w,hw,p⟩ := Fold.evaluateP dp (fun _ => rfl) (foldFree ok) (hdRun r) (tlRun r)
  have e := p h
  subst w
  exact hw

private theorem freeOfSeen (ok : Source.Checked B c l) {a : M}
    (h : H.Seen B c l 1 [a,x]) : Runs Raw.free (pair x a) (num 0) := by
  refine noFree (x := x) (A := fun n => H.Seen B c l 1 [n,x]) ⟨?_,?_⟩ h
  · have hd := H.digit_def B c
    unfold Definable H.Seen H.pack
    simp only [List.foldr]
    unfold pair S
    definable
  · intro n hn
    obtain ⟨m,hm,row⟩ := ok.absent hn
    rcases row with r|⟨p,e,hp⟩|⟨p,q,e,hp,hq⟩|⟨i,p,e,hp⟩
    · exact .inl r
    · exact .inr (.inl ⟨p,e,Source.earlier hm hp⟩)
    · exact .inr (.inr (.inl ⟨p,q,e,Source.earlier hm hp,Source.earlier hm hq⟩))
    · exact .inr (.inr (.inr ⟨i,p,e,hp.imp id (fun h' => Source.earlier hm h')⟩))

private def Below (x n : M) := lt n x ∧ Syntax.Formed n

/-- A name above a formed formula code is absent in the actual scanner. -/
theorem high {a : M} (w : Syntax.Formed a) (h : lt a x) : Runs Raw.free (pair x a) (num 0) := by
  refine noFree (x := x) (A := Below x) ⟨?_,?_⟩ ⟨h,w⟩
  · have df := Syntax.formed_def (M := M)
    unfold Definable Below
    definable
  · rintro n ⟨hn,wn⟩
    have row : Syntax.Shape (Below x) n :=
      Syntax.map (Syntax.unfolded wn) (fun _ lt' form => ⟨lt_trans lt' hn,form⟩)
    rcases row with ⟨i,j,t⟩|u|v|⟨i,p,e,hp⟩
    · have ne (a b : M) (ha : lt a b) (hb : lt b x) : a ≠ x := by
        rintro rfl
        exact lt_irrefl _ (lt_trans ha hb)
      refine .inl ⟨i,j,t,?_⟩
      rcases t with rfl|rfl
      all_goals
        constructor
        · exact ne _ _ (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) hn
        · exact ne _ _ (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) hn
    · exact .inr (.inl u)
    · exact .inr (.inr (.inl v))
    · exact .inr (.inr (.inr ⟨i,p,e,.inr hp⟩))

theorem free (ok : Source.Checked B c l) {a x : M} (_ha : WellFormed.Known B c l a)
    (h : H.Seen B c l 1 [a,x]) : Runs Raw.free (pair x a) (num 0) :=
  freeOfSeen ok h

private def Cases (B c l x y n : M) :=
  (∃ i j, IsAtom n i j) ∨
  (∃ a, n = negS a ∧ Allowed B c l x y a) ∨
  (∃ a b, n = impS a b ∧ Allowed B c l x y a ∧ Allowed B c l x y b) ∨
  (∃ i a, n = allS i a ∧ (i = x ∨
    (Allowed B c l x y a ∧ (i = y → H.Seen B c l 1 [a,x]))))

private theorem absentCases (ok : Source.Checked B c l)
    (s : H.Seen B c l 1 [n,x]) : Cases B c l x y n := by
  obtain ⟨m,hm,row⟩ := ok.absent s
  rcases row with ⟨i,j,t,_⟩|⟨a,e,ha⟩|⟨a,b,e,ha,hb⟩|⟨i,a,e,ha⟩
  · exact Or.inl ⟨i,j,t⟩
  · exact Or.inr (Or.inl ⟨a,e,Or.inl (Source.earlier hm ha)⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨a,b,e,Or.inl (Source.earlier hm ha),Or.inl (Source.earlier hm hb)⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨i,a,e,?_⟩))
    rcases ha with hi|ha
    · exact Or.inl hi
    · exact Or.inr ⟨Or.inl (Source.earlier hm ha),fun _ => Source.earlier hm ha⟩

private theorem allowedCases (ok : Source.Checked B c l)
    (s : Allowed B c l x y n) : Cases B c l x y n := by
  rcases s with hs|⟨r,hr⟩
  · exact absentCases ok hs
  obtain ⟨m,hm,row⟩ := ok.replace hr
  rcases row with ⟨ha,_⟩ | ⟨i,j,_,_,_,_,t⟩ | ⟨a,b,e,_,ha⟩ |
    ⟨a,b,p,q,e,_,ha,hb⟩ | ⟨i,a,b,e,_,_,hi,ha⟩
  · exact absentCases ok (Source.earlier hm ha)
  · exact Or.inl ⟨i,j,t.imp And.left And.left⟩
  · exact Or.inr (Or.inl ⟨a,e,Or.inr ⟨b,Source.earlier hm ha⟩⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨a,b,e,Or.inr ⟨p,Source.earlier hm ha⟩,Or.inr ⟨q,Source.earlier hm hb⟩⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨i,a,e,Or.inr ⟨Or.inr ⟨b,Source.earlier hm ha⟩,fun eq => (hi eq).elim⟩⟩))

/-- Any definable family closed under the free-for subqueries
suffices. An occurrence of the incoming name under a matching binder
is checked by the actual free-name program. -/
structure Permitted (x y : M) (A : M → Prop) : Prop where
  defn : Definable A
  row : ∀ {n}, A n →
    (∃ i j, IsAtom n i j) ∨
    (∃ a, n = negS a ∧ A a) ∨
    (∃ a b, n = impS a b ∧ A a ∧ A b) ∨
    (∃ i a, n = allS i a ∧ (i = x ∨
      (A a ∧ (i = y → Runs Raw.free (pair x a) (num 0)))))

private def Supported (A : M → Prop) (n w : M) := A n → w = num 1

private theorem zeroFor (ok : Permitted x y A) : Supported A (num 0) (num 0) := by
  intro s
  have ne (k : Nat) (xs : List M) : num 0 ≠ H.pack k xs := by
    intro e
    have e' : lt (num 0) (H.pack k xs) := pair_pos _ _
    rw [← e] at e'
    exact lt_irrefl _ e'
  rcases ok.row s with ⟨i,j,t⟩|⟨a,e,_⟩|⟨a,b,e,_⟩|⟨i,a,e,_⟩
  · exact (Or.elim t (ne 0 [i,j]) (ne 1 [i,j])).elim
  · exact (ne 2 [a] e).elim
  · exact (ne 3 [a,b] e).elim
  · exact (ne 4 [i,a] e).elim

private theorem stepFor (ok : Permitted x y A) (fd : Fold.Fields n u v)
    (p : Supported A u g) (q : Supported A v h)
    (seen : A n) :
    Runs safeStep (pair (pair x y) (pair n (pair g h))) (num 1) := by
  have run := idRun (pair (pair x y) (pair n (pair g h)))
  have xx := hdRun (hdRun run)
  have yy := tlRun (hdRun run)
  have nn := hdRun (tlRun run)
  have rr := tlRun (tlRun run)
  dsimp only [safeStep]
  rcases ok.row seen with ⟨i,j,t⟩ | ⟨a,rfl,ha⟩ | ⟨a,b,rfl,ha,hb⟩ | ⟨i,a,rfl,ha⟩
  · rcases t with rfl|rfl
    · exact mux0 (hdRun nn) (litRun 1 _)
    · exact mux1 (hdRun nn) (litRun 1 _)
  · have eu := fd.1 (num 2) a (num 0) rfl
    subst u
    have eg := p ha
    subst g
    exact mux2 (hdRun nn) (hdRun rr)
  · have eu := fd.1 (num 3) a (pair b (num 0)) rfl
    have ev := fd.2 (num 3) a b (num 0) rfl
    subst u v
    have eg := p ha
    have eh := q hb
    subst g h
    exact mux3 (hdRun nn) (ifPos (hdRun rr) (litRun 1 _) (tlRun rr))
  · refine mux4 (hdRun nn) ?_
    have ii := hdRun (tlRun nn)
    by_cases e : i = x
    · subst i
      exact ifPos ii xx (litRun 1 _)
    obtain ⟨hs,hf⟩ := ha.resolve_left e
    have ev := fd.2 (num 4) i a (num 0) rfl
    subst v
    have eh := q hs
    subst h
    refine ifNeg ii xx e ?_
    by_cases ey : i = y
    · have fr := compRun (pairRun xx (hdRun (tlRun (tlRun nn)))) (hf ey)
      subst i
      exact ifPos ii yy (ifNeg fr (litRun 1 _) (distinct 0 1 (by decide)) (tlRun rr))
    · exact ifNeg ii yy ey (tlRun rr)

private theorem algFor (ok : Permitted x y A) :
    Fold.AlgebraP safeStep (pair x y) (Supported A) := by
  intro n u v _ fd g h p q
  by_cases s : A n
  · exact ⟨num 1,stepFor ok fd p q s,fun _ => rfl⟩
  obtain ⟨w,hw⟩ := total safeStep (pair (pair x y) (pair n (pair g h)))
  exact ⟨w,hw,fun t => (s t).elim⟩

theorem Permitted.safe (ok : Permitted x y A) {a : M} (h : A a) :
    Runs Raw.safe (pair x (pair y a)) (num 1) := by
  have dp : Definable₂ (Supported A) := by
    have hd := ok.defn
    unfold Definable₂ Supported
    definable
  have r := idRun (pair x (pair y a))
  obtain ⟨w,hw,p⟩ := Fold.evaluateP dp (zeroFor ok) (algFor ok)
    (pairRun (hdRun r) (hdRun (tlRun r))) (tlRun (tlRun r))
  have e := p h
  subst w
  exact hw

theorem safe {a x y u : M} (ok : Source.Checked B c l) (_ha : WellFormed.Known B c l a)
    (h : H.Seen B c l 2 [a,x,y,u]) : Runs Raw.safe (pair x (pair y a)) (num 1) := by
  refine Permitted.safe (A := Allowed B c l x y) (x := x) (y := y) ⟨?_,?_⟩ (.inr ⟨u,h⟩)
  · have hd := H.digit_def B c
    unfold Definable Allowed H.Seen H.pack
    simp only [List.foldr]
    unfold pair S
    definable
  · intro n hn
    rcases allowedCases ok hn with a|b|d|⟨i,t,eq,under⟩
    · exact .inl a
    · exact .inr (.inl b)
    · exact .inr (.inr (.inl d))
    · refine .inr (.inr (.inr ⟨i,t,eq,?_⟩))
      exact under.imp id (fun e => ⟨e.1,fun hi => freeOfSeen ok (e.2 hi)⟩)

end LTF.B.FromTape.Absence
