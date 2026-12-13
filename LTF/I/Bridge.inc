/- Structural comparison of the outer calculi, including open derivations. -/
namespace LTF.I.Bridge
variable {n m : Nat}

def toHTerm : Laver.Arith.Term n → LaverReflection.Term n
  | .var i => .var i
  | .num j => .num j
  | .add x y => .add (toHTerm x) (toHTerm y)
  | .mul x y => .mul (toHTerm x) (toHTerm y)
  | .pow x y => .pow (toHTerm x) (toHTerm y)

def toH {n : Nat} : Laver.Arith.Form n → LaverReflection.Form n
  | .eq x y => .eq (toHTerm x) (toHTerm y)
  | .lt x y => .lt (toHTerm x) (toHTerm y)
  | .neg p => .neg (toH p)
  | .imp p q => .imp (toH p) (toH q)
  | .all p => .all (toH p)

def toHSub (s : Laver.Arith.Sub n m) : LaverReflection.Sub n m := fun i => toHTerm (s i)

theorem toHTerm_sub (t : Laver.Arith.Term n) (s : Laver.Arith.Sub n m) :
    toHTerm (t.sub s) = (toHTerm t).sub (toHSub s) := by
  induction t <;> simp_all [toHTerm, Laver.Arith.Term.sub, LaverReflection.Term.sub, toHSub]

theorem toHTerm_shift (t : Laver.Arith.Term n) :
    toHTerm t.lift = (toHTerm t).sub (LaverReflection.shift n) := by
  induction t <;> simp_all [toHTerm, Laver.Arith.Term.lift, LaverReflection.Term.sub, LaverReflection.shift]

theorem toHSub_up (s : Laver.Arith.Sub n m) :
    toHSub (Laver.Arith.Sub.up s) = LaverReflection.up (toHSub s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact toHTerm_shift (s j)

theorem toH_sub (p : Laver.Arith.Form n) (s : Laver.Arith.Sub n m) :
    toH (p.sub s) = (toH p).sub (toHSub s) := by
  induction p generalizing m <;>
    simp_all [toH, Laver.Arith.Form.sub, LaverReflection.Form.sub, toHTerm_sub, toHSub_up]

theorem toH_inst (p : Laver.Arith.Form (n+1)) (t : Laver.Arith.Term n) :
    toH (p.inst t) = (toH p).inst (toHTerm t) := by
  rw [Laver.Arith.Form.inst, toH_sub, LaverReflection.Form.inst]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem toH_lift (p : Laver.Arith.Form n) :
    toH p.lift = (toH p).lift := by
  rw [Laver.Arith.Form.lift, toH_sub]
  rfl

theorem toH_ctx (Γ : Laver.Arith.Context n) :
    (Laver.Arith.raiseCtx Γ).map toH = LaverReflection.weaken (Γ.map toH) := by
  simp only [Laver.Arith.raiseCtx, LaverReflection.weaken, List.map_map, Function.comp_def, toH_lift]

theorem toHSub_step (n : Nat) : toHSub (Laver.Arith.succSub n) = LaverReflection.step n := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem toH_peano {p : Laver.Arith.Form n} (h : Laver.Arith.Peano p) : LaverReflection.Peano (toH p) := by
  cases h with
  | numeral k => exact .numeral k
  | nz x => exact .nz (toHTerm x)
  | inj x y => exact .inj (toHTerm x) (toHTerm y)
  | add0 x => exact .add0 (toHTerm x)
  | addS x y => exact .addS (toHTerm x) (toHTerm y)
  | mul0 x => exact .mul0 (toHTerm x)
  | mulS x y => exact .mulS (toHTerm x) (toHTerm y)
  | pow0 x => exact .pow0 (toHTerm x)
  | powS x y => exact .powS (toHTerm x) (toHTerm y)
  | ldef x y =>
    change LaverReflection.Peano (.iff (.lt (toHTerm x) (toHTerm y))
      (.ex (.eq (toHTerm y.lift) (.add (toHTerm x.lift) (.add (.var 0) (.num 1))))))
    rw [toHTerm_shift, toHTerm_shift]
    exact .order _ _
  | induction p =>
    change LaverReflection.Peano (.imp (toH (p.inst (.num 0)))
      (.imp (.all (.imp (toH p) (toH (p.sub (Laver.Arith.succSub n))))) (.all (toH p))))
    rw [toH_inst, toH_sub, toHSub_step]
    exact .ind (toH p)

theorem toH_proof {Γ : Laver.Arith.Context n} {p : Laver.Arith.Form n}
    (h : Laver.Arith.Proof Γ p) : LaverReflection.Derives (Γ.map toH) (toH p) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_,h,rfl⟩)
  | base h => exact .ax (toH_peano h)
  | weak _ incl ih =>
    refine .weak ih ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨_,incl y hy,rfl⟩
  | intro _ ih => exact .intro ih
  | mp _ _ ih jh => exact .mp ih jh
  | pair _ _ ih jh => exact .pair ih jh
  | fst _ ih => exact .left ih
  | snd _ ih => exact .right ih
  | reductio _ _ ih jh => exact .raa ih jh
  | negI _ _ ih jh => exact .neg ih jh
  | gen _ ih =>
    rw [toH_ctx] at ih
    exact .gen ih
  | spec _ t ih =>
    rw [toH_inst]
    exact .spec ih (toHTerm t)
  | fresh _ ih =>
    rw [toH_ctx]
    exact .fresh ih
  | exI t _ ih =>
    rw [toH_inst] at ih
    exact .exI (toHTerm t) ih
  | exE _ _ ih jh =>
    rw [List.map_cons, toH_ctx, toH_lift] at jh
    exact .exE ih jh
  | refl t => exact .refl (toHTerm t)
  | replace p _ _ ih jh =>
    rw [toH_inst] at jh ⊢
    exact .subst (toH p) ih jh


def fromHTerm : LaverReflection.Term n → Laver.Arith.Term n
  | .var i => .var i
  | .num j => .num j
  | .add x y => .add (fromHTerm x) (fromHTerm y)
  | .mul x y => .mul (fromHTerm x) (fromHTerm y)
  | .pow x y => .pow (fromHTerm x) (fromHTerm y)

def fromH {n : Nat} : LaverReflection.Form n → Laver.Arith.Form n
  | .eq x y => .eq (fromHTerm x) (fromHTerm y)
  | .lt x y => .lt (fromHTerm x) (fromHTerm y)
  | .neg p => .neg (fromH p)
  | .imp p q => .imp (fromH p) (fromH q)
  | .all p => .all (fromH p)

def fromHSub (s : LaverReflection.Sub n m) : Laver.Arith.Sub n m := fun i => fromHTerm (s i)

theorem fromHTerm_sub (t : LaverReflection.Term n) (s : LaverReflection.Sub n m) :
    fromHTerm (t.sub s) = (fromHTerm t).sub (fromHSub s) := by
  induction t <;> simp_all [fromHTerm, LaverReflection.Term.sub, Laver.Arith.Term.sub, fromHSub]

theorem fromHTerm_shift (t : LaverReflection.Term n) :
    fromHTerm (t.sub (LaverReflection.shift n)) = (fromHTerm t).lift := by
  induction t <;> simp_all [fromHTerm, LaverReflection.Term.sub, LaverReflection.shift, Laver.Arith.Term.lift]

theorem fromHSub_up (s : LaverReflection.Sub n m) :
    fromHSub (LaverReflection.up s) = Laver.Arith.Sub.up (fromHSub s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact fromHTerm_shift (s j)

theorem fromH_sub (p : LaverReflection.Form n) (s : LaverReflection.Sub n m) :
    fromH (p.sub s) = (fromH p).sub (fromHSub s) := by
  induction p generalizing m <;>
    simp_all [fromH, LaverReflection.Form.sub, Laver.Arith.Form.sub, fromHTerm_sub, fromHSub_up]

theorem fromH_inst (p : LaverReflection.Form (n+1)) (t : LaverReflection.Term n) :
    fromH (p.inst t) = (fromH p).inst (fromHTerm t) := by
  rw [LaverReflection.Form.inst, fromH_sub, Laver.Arith.Form.inst]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem fromH_lift (p : LaverReflection.Form n) :
    fromH p.lift = (fromH p).lift := by
  rw [LaverReflection.Form.lift, fromH_sub]
  rfl

theorem fromH_ctx (Γ : LaverReflection.Context n) :
    (LaverReflection.weaken Γ).map fromH = Laver.Arith.raiseCtx (Γ.map fromH) := by
  simp only [LaverReflection.weaken, Laver.Arith.raiseCtx, List.map_map, Function.comp_def, fromH_lift]

theorem fromHSub_step (n : Nat) : fromHSub (LaverReflection.step n) = Laver.Arith.succSub n := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem fromH_peano {p : LaverReflection.Form n} (h : LaverReflection.Peano p) : Laver.Arith.Peano (fromH p) := by
  cases h with
  | numeral k => exact .numeral k
  | nz x => exact .nz (fromHTerm x)
  | inj x y => exact .inj (fromHTerm x) (fromHTerm y)
  | add0 x => exact .add0 (fromHTerm x)
  | addS x y => exact .addS (fromHTerm x) (fromHTerm y)
  | mul0 x => exact .mul0 (fromHTerm x)
  | mulS x y => exact .mulS (fromHTerm x) (fromHTerm y)
  | pow0 x => exact .pow0 (fromHTerm x)
  | powS x y => exact .powS (fromHTerm x) (fromHTerm y)
  | order x y =>
    change Laver.Arith.Peano (.iff (.lt (fromHTerm x) (fromHTerm y))
      (.ex (.eq (fromHTerm (y.sub (LaverReflection.shift n))) (.add (fromHTerm (x.sub (LaverReflection.shift n))) (.add (.var 0) (.num 1))))))
    rw [fromHTerm_shift, fromHTerm_shift]
    exact .ldef _ _
  | ind p =>
    change Laver.Arith.Peano (.imp (fromH (p.inst (.num 0)))
      (.imp (.all (.imp (fromH p) (fromH (p.sub (LaverReflection.step n))))) (.all (fromH p))))
    rw [fromH_inst, fromH_sub, fromHSub_step]
    exact .induction (fromH p)

theorem fromH_proof {Γ : LaverReflection.Context n} {p : LaverReflection.Form n}
    (h : LaverReflection.Derives Γ p) : Laver.Arith.Proof (Γ.map fromH) (fromH p) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_,h,rfl⟩)
  | ax h => exact .base (fromH_peano h)
  | weak _ incl ih =>
    refine .weak ih ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨_,incl y hy,rfl⟩
  | intro _ ih => exact .intro ih
  | mp _ _ ih jh => exact .mp ih jh
  | pair _ _ ih jh => exact .pair ih jh
  | left _ ih => exact .fst ih
  | right _ ih => exact .snd ih
  | raa _ _ ih jh => exact .reductio ih jh
  | neg _ _ ih jh => exact .negI ih jh
  | gen _ ih =>
    rw [fromH_ctx] at ih
    exact .gen ih
  | spec _ t ih =>
    rw [fromH_inst]
    exact .spec ih (fromHTerm t)
  | fresh _ ih =>
    rw [fromH_ctx]
    exact .fresh ih
  | exI t _ ih =>
    rw [fromH_inst] at ih
    exact .exI (fromHTerm t) ih
  | exE _ _ ih jh =>
    rw [List.map_cons, fromH_ctx, fromH_lift] at jh
    exact .exE ih jh
  | refl t => exact .refl (fromHTerm t)
  | subst p _ _ ih jh =>
    rw [fromH_inst] at jh ⊢
    exact .replace (fromH p) ih jh

theorem from_to_term (x : Laver.Arith.Term n) : fromHTerm (toHTerm x) = x := by
  induction x <;> simp_all [toHTerm, fromHTerm]

theorem to_from_term (x : LaverReflection.Term n) : toHTerm (fromHTerm x) = x := by
  induction x <;> simp_all [toHTerm, fromHTerm]

theorem from_to (p : Laver.Arith.Form n) : fromH (toH p) = p := by
  induction p <;> simp_all [toH, fromH, from_to_term]

theorem to_from (p : LaverReflection.Form n) : toH (fromH p) = p := by
  induction p <;> simp_all [toH, fromH, to_from_term]

theorem proof_iff (Γ : Laver.Arith.Context n) (p : Laver.Arith.Form n) :
    Laver.Arith.Proof Γ p ↔ LaverReflection.Derives (Γ.map toH) (toH p) := by
  refine ⟨toH_proof, fun h => ?_⟩
  simpa [Function.comp_def, from_to] using fromH_proof h

theorem pa_iff (p : Laver.Arith.Form 0) :
    Laver.Arith.PA p ↔ LaverReflection.PA (toH p) :=
  proof_iff [] p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem toH_cyclic : toH LTF.I.Period.cyclicSentence = LaverReflection.LT := by
  rfl

theorem cyclic_iff (r : Laver.Arith.Form 0) :
    Laver.Arith.PA (.iff LTF.I.Period.cyclicSentence r) ↔
      LaverReflection.PA (.iff LaverReflection.LT (toH r)) := by
  rw [pa_iff]
  change LaverReflection.PA (.iff (toH LTF.I.Period.cyclicSentence) (toH r)) ↔ _
  rw [toH_cyclic]

/-- The left sides agree by the shared PA proof. This gives
a comparison for the translation of r, without identifying it with
any other definition of reflection. -/
theorem transport_goal (r : Laver.Arith.Form 0)
    :
    Laver.Arith.PA (.iff Laver.Arith.ltSentence r) ↔
      LaverReflection.PA (.iff LaverReflection.LT (toH r)) := by
  have period := LTF.I.Tables.periodPA
  rw [← cyclic_iff]
  exact ⟨fun h => .pair (period.snd.chain h.fst) (h.snd.chain period.fst),
    fun h => .pair (period.fst.chain h.fst) (h.snd.chain period.snd)⟩

end LTF.I.Bridge
