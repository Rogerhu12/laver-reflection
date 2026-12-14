import LTF.F.BlankCover

/-! The length hidden in an H5 residual is recoverable even without
any soundness theorem for the translation or positive diagrams. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint.Decode

variable {M : Type} [Ops M] [IsPA M]

private theorem trialForNames (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) :
    ∃ r, sat (ext r (ext (S (add (ρ 2) (ρ 1))) ρ)) I.datum.trial := by
  obtain ⟨r,h⟩ := failureAt ρ ctx (S (add (ρ 2) (ρ 1)))
  exact ⟨r,((sat_and ..).mp h).1⟩

open LaverReflection (plus inc)

private def nameFields (n : Nat) : Sub 5 (n+5) :=
  Fin.cases (motive := fun _ => Term (n+5)) (.var 0) (Fin.cases
    (inc (plus (LaverReflection.slot 0) (LaverReflection.slot 1)) (n+5))
    (fun j => LaverReflection.slot (2 - j.val) (n+5)))

private def layout (n : Nat) (t k : Term (n+4)) (A B C : Form (n+4)) (X Y : Form (n+6)) :
    Form n :=
  .ex (.ex (.ex (.ex (.and A (.and B (.and (.eq t (.add k (.var 1))) (.and C
    (.all (.imp (I.datum.trial.sub (nameFields n))
      (.ex (.and (.and (LTF.A.Outer.suffix (LaverReflection.slot (n-1) (n+6)) (.var 3) (.num 0)) X)
        Y)))))))))))

private theorem extractLength (n : Nat) (t k : Term (n+4)) (A B C : Form (n+4))
    (X Y : Form (n+6)) (σ : Fin n → M) (r : M)
    (get : ∀ b c d p, sat (ext r (ext p (ext d (ext c (ext b σ)))))
      (I.datum.trial.sub (nameFields n)))
    (h : sat σ (layout n t k A B C X Y)) :
    ∃ b c d p v, val (ext p (ext d (ext c (ext b σ)))) t =
        add (val (ext p (ext d (ext c (ext b σ)))) k) d ∧
      Drops (val (ext v (ext r (ext p (ext d (ext c (ext b σ))))))
        (LaverReflection.slot (n-1) (n+6))) d (num 0) := by
  rw [layout,sat_ex] at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := (sat_ex ..).mp hb
  obtain ⟨d,hd⟩ := (sat_ex ..).mp hc
  obtain ⟨p,hp⟩ := (sat_ex ..).mp hd
  have z := (sat_and ..).mp ((sat_and ..).mp ((sat_and ..).mp hp).2).2
  have allNames := ((sat_and ..).mp z.2).2
  rw [sat] at allNames
  have atR := allNames r
  rw [sat] at atR
  obtain ⟨v,hv⟩ := (sat_ex ..).mp (atR (get b c d p))
  have suffix := ((sat_and ..).mp ((sat_and ..).mp hv).1).1
  rw [sat_suffix] at suffix
  exact ⟨b,c,d,p,v,z.1,suffix⟩

private theorem signShape :
    ∃ (A B C : Form 10) (X Y : Form 12),
      LTF.Endpoint.block.selected = layout 6 (.var 6) (.num 0) A B C X Y :=
  ⟨_,_,_,_,_,rfl⟩

theorem signLength (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) (m t e : M)
    (h : sat (ext e (ext m (ext t ρ))) LTF.Endpoint.block.selected) :
    Drops e t (num 0) := by
  obtain ⟨A,B,C,X,Y,shape⟩ := signShape
  rw [shape] at h
  obtain ⟨r,hr⟩ := trialForNames ρ ctx
  have get (b c d p : M) : sat (ext r (ext p (ext d (ext c (ext b (ext e (ext m (ext t ρ))))))))
      (I.datum.trial.sub (nameFields 6)) := by
    rw [sat_sub]
    have eq : (fun j => val (ext r (ext p (ext d (ext c (ext b (ext e (ext m (ext t ρ))))))))
        (nameFields 6 j)) = ext r (ext (S (add (ρ 2) (ρ 1))) ρ) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [eq]
    exact hr
  obtain ⟨b,c,d,p,v,len,suffix⟩ := extractLength _ _ _ A B C X Y _ r get h
  have eq : t = add (num 0) d := len
  rw [zero_add] at eq
  rw [eq]
  exact suffix

private theorem bodyShape :
    ∃ (A B C : Form 11) (X Y : Form 13),
      LTF.Endpoint.block.continuation = layout 7 (.var 7) (.var 5) A B C X Y :=
  ⟨_,_,_,_,_,rfl⟩

theorem bodyLength (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) (m t k e : M)
    (h : sat (ext e (ext k (ext m (ext t ρ)))) LTF.Endpoint.block.continuation) :
    ∃ d, t = add k d ∧ Drops e d (num 0) := by
  obtain ⟨A,B,C,X,Y,shape⟩ := bodyShape
  rw [shape] at h
  obtain ⟨r,hr⟩ := trialForNames ρ ctx
  have get (b c d p : M) : sat (ext r (ext p (ext d (ext c (ext b (ext e (ext k (ext m (ext t ρ)))))))))
      (I.datum.trial.sub (nameFields 7)) := by
    rw [sat_sub]
    have eq : (fun j => val (ext r (ext p (ext d (ext c (ext b (ext e (ext k (ext m (ext t ρ)))))))))
        (nameFields 7 j)) = ext r (ext (S (add (ρ 2) (ρ 1))) ρ) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [eq]
    exact hr
  obtain ⟨b,c,d,p,v,len,suffix⟩ := extractLength _ _ _ A B C X Y _ r get h
  exact ⟨d,len,suffix⟩

theorem nilLength {d : M} (h : Drops (num 0) d (num 0)) : d = num 0 := by
  have a := drops_budget h
  rw [add_zero] at a
  exact le_antisymm a (zero_le _)

theorem singletonLength {x d : M} (h : Drops (pair x (num 0)) d (num 0)) :
    d = S (num 0) := by
  rcases zero_or_succ d with rfl | ⟨k,rfl⟩
  · have h0 := drops_zero.mp h
    have pos := pair_pos x (num 0)
    rw [← h0] at pos
    exact (not_lt_zero _ pos).elim
  · exact congrArg S (nilLength (drops_cons_iff.mp h))

theorem chosenChild (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (i r z u t m k v : M)
    (h : sat (ext v (ext (num 0) (ext k (frame ρ i r z u t m))))
      (decision LTF.Endpoint.block)) :
    t = S k ∧ ∃ x, v = pair x (num 0) ∧
      sat (ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ)))))) LTF.Endpoint.block.number ∧
      sat (ext v (ext k (ext m (ext t ρ)))) LTF.Endpoint.block.continuation := by
  let σ := frame ρ i r z u t m
  let η := ext v (ext (num 0) (ext k σ))
  have both := (sat_and ..).mp ((sat_and ..).mp h).1
  obtain ⟨x,hx⟩ := (sat_ex ..).mp both.1
  have digit := (sat_and ..).mp hx
  have eq : v = pair x (num 0) := digit.1
  have child := both.2
  rw [Chase.childAt,sat_sub,Block.body,sat_sub] at child
  have a : (fun j => val (fun s => val η ((Sub.shift 10).up s)) (Block.fields.up.up j)) =
      ext v (ext k (ext m (ext t ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [a] at child
  obtain ⟨d,ht,hd⟩ := bodyLength ρ ctx m t k v child
  rw [eq] at hd
  rw [singletonLength hd,add_succ,add_zero] at ht
  refine ⟨ht,x,eq,?_,child⟩
  have dom := digit.2
  rw [Block.domain,sat_sub] at dom
  have b : (fun j => val (ext x η) (Block.fields.up.up.up.up j)) =
      ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ))))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [b] at dom
  exact dom

#check chosenChild
#print axioms chosenChild
#print axioms signLength
end LTF.F.Live
