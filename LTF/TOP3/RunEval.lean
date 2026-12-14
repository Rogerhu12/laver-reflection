import LTF.TOP3.RunTotal

/-! Equations for the internal evaluator of the actual graph. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B
variable {M : Type} [Ops M] {n : Nat}
  {a b c f : Raw.A} {x d i j k p q y z : M}

variable [IsPA M]

noncomputable def hd (x : M) := eval Raw.A.id.hd x
noncomputable def tl (x : M) := eval Raw.A.id.tl x
noncomputable def sub (x y : M) := eval (.sub Raw.A.id.hd Raw.A.id.tl) (pair x y)
noncomputable def iter (f : Raw.A) (x d k : M) :=
  Classical.choose (loopTotal (total f) x d k)

theorem iterSpec (f : Raw.A) (x d k : M) : Loop f x d k (iter f x d k) :=
  Classical.choose_spec (loopTotal (total f) x d k)

theorem iterDef (f : Raw.A) (x d : M) : Definable₂ (fun k y => iter f x d k = y) := by
  have e : (fun k y => iter f x d k = y) = Loop f x d := by
    funext k y
    apply propext
    exact ⟨fun g => g ▸ iterSpec f x d k,loopUnique (iterSpec f x d k)⟩
  rw [e]
  exact loopDef f x d

theorem iterZero (f : Raw.A) (x d : M) : iter f x d (num 0) = d :=
  loopUnique (iterSpec f x d (num 0)) (loopZero f x d)

theorem iterNext (f : Raw.A) (x d k : M) :
    iter f x d (S k) = eval f (pair x (pair k (iter f x d k))) :=
  loopUnique (iterSpec f x d (S k)) (loopStep (iterSpec f x d k) (run f (pair x (pair k (iter f x d k)))))

theorem atId (x : M) : eval .id x = x := runId (run ..)
theorem atLit (n : Nat) (x : M) : eval (.lit n) x = num n := runLit (run ..)

theorem atComp (f a : Raw.A) (x : M) : eval (.comp f a) x = eval f (eval a x) := by
  obtain ⟨w,h,g⟩ := runComp (run (.comp f a) x)
  rw [value h,value g]

theorem atPair (a b : Raw.A) (x : M) : eval (.pair a b) x = pair (eval a x) (eval b x) := by
  obtain ⟨u,v,h,g,e⟩ := runPair (run (.pair a b) x)
  rw [value h,value g,e]

theorem atAdd (a b : Raw.A) (x : M) : eval (.add a b) x = add (eval a x) (eval b x) := by
  obtain ⟨u,v,h,g,e⟩ := readAdd (run (.add a b) x)
  rw [value h,value g,e]

open Classical in
theorem atIf (a b c f : Raw.A) (x : M) :
    eval (.ite a b c f) x = if eval a x = eval b x then eval c x else eval f x := by
  obtain ⟨u,v,h,g,e⟩ := runIf (run (.ite a b c f) x)
  rcases e with ⟨e,t⟩|⟨e,t⟩
  · rw [if_pos ((value h).trans (e.trans (value g).symm)),value t]
  · rw [if_neg (fun q => e ((value h).symm.trans (q.trans (value g)))),value t]

theorem atPrim (a b f : Raw.A) (x : M) :
    eval (.prim a b f) x = iter f x (eval a x) (eval b x) :=
  value (fromLoop (run a x) (run b x) (iterSpec f x (eval a x) (eval b x)))

theorem hdPair (x y : M) : hd (pair x y) = x := fstOf (run ..)
theorem tlPair (x y : M) : tl (pair x y) = y := sndOf (run ..)

theorem hdZero : hd (num 0 : M) = num 0 := by
  obtain ⟨u,h,⟨_,e⟩|⟨v,e⟩⟩ := runHd (run Raw.A.id.hd (num 0 : M))
  · exact e
  · exact (nonzero _ _ (e.symm.trans (runId h))).elim

theorem tlZero : tl (num 0 : M) = num 0 := by
  obtain ⟨u,h,⟨_,e⟩|⟨v,e⟩⟩ := runTl (run Raw.A.id.tl (num 0 : M))
  · exact e
  · exact (nonzero _ _ (e.symm.trans (runId h))).elim

theorem atHd (a : Raw.A) (x : M) : eval a.hd x = hd (eval a x) := by
  rcases H.zero_or_pair (eval a x) with e|⟨u,v,e⟩
  · rw [e,hdZero]
    obtain ⟨u,h,⟨_,p⟩|⟨v,p⟩⟩ := runHd (run a.hd x)
    · exact p
    · exact (nonzero _ _ (p.symm.trans ((value h).symm.trans e))).elim
  · rw [e,hdPair]
    exact hdOf (q := v) (fun _ h => (value h).symm.trans e) (run ..)

theorem atTl (a : Raw.A) (x : M) : eval a.tl x = tl (eval a x) := by
  rcases H.zero_or_pair (eval a x) with e|⟨u,v,e⟩
  · rw [e,tlZero]
    obtain ⟨u,h,⟨_,p⟩|⟨v,p⟩⟩ := runTl (run a.tl x)
    · exact p
    · exact (nonzero _ _ (p.symm.trans ((value h).symm.trans e))).elim
  · rw [e,tlPair]
    exact tlOf (p := u) (fun _ h => (value h).symm.trans e) (run ..)

#print axioms atPrim
#print axioms atHd
#print axioms atTl
end LTF.TOP3.Run
