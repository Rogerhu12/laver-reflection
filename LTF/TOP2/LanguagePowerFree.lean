import LTF.TOP2.BranchJoint

/-!
# Comparing assignments on the free slots of an open test

Use the original compiled commands on both assignments. The binder
argument from BranchJoint also applies when the untouched slots are
only required to agree at the free indices of the input.
-/
namespace LTF.TOP3.Command.Charge.Binary
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP2
open LTF.TOP2.Branch.Alpha (Aligned Match under)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b v n : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {atom : M → M → Prop}
  {q : M → M → Prop} {a c x y : M}

private theorem carryAligned (L : Series T h H l) (p : Env.Finite P b) (d : M)
    (q : M → M → Prop) :
    Portable (Env.slots p d) (Aligned (layout L p d) q) := by
  intro j e f r i k a z
  change Env.At d b (Env.act p d j e) i z ↔ Env.At d b (Env.act p d j f) k z
  constructor
  · intro hit
    obtain ⟨_,m,w,u,g⟩ := ((Env.acts p d j e).2 i z).mp hit
    have readAt : Env.At d b f k w := (r i k a w).mp u
    exact ((Env.acts p d j f).2 k z).mpr ⟨readAt.1,m,w,readAt,g⟩
  intro hit
  obtain ⟨_,m,w,u,g⟩ := ((Env.acts p d j f).2 k z).mp hit
  have readAt : Env.At d b e i w := (r i k a w).mpr u
  exact ((Env.acts p d j e).2 i z).mpr ⟨readAt.1,m,w,readAt,g⟩

private theorem projectAligned {r : M} {U V : M → Prop}
    (hx : lt x d) (hy : lt y d)
    (m : Matches L (Env.slots p d) r (Aligned (layout L p d) (under q x y)) U V) :
    Matches L (Env.slots p d) r (Aligned (layout L p d) q)
      (Projected L (Env.edit p d) r x U) (Projected L (Env.edit p d) r y V) := by
  intro i j e f left right same
  constructor
  · rintro ⟨_,⟨n,t,u,z,eqn,rfl,inside,edit⟩,yes⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj eqn
    obtain ⟨w,ok,off,pair⟩ := Branch.Alpha.left (layout L p d) same hx hy
      right.2.2.2 inside.2.2.2 edit
    have active := right.fill ok
    exact ⟨_,⟨_,_,_,_,rfl,rfl,active,off⟩,(m _ _ _ _ inside active pair).mp yes⟩
  · rintro ⟨_,⟨n,t,u,z,eqn,rfl,inside,edit⟩,yes⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj eqn
    obtain ⟨w,ok,off,pair⟩ := Branch.Alpha.right (layout L p d) same hx hy
      left.2.2.2 inside.2.2.2 edit
    have active := left.fill ok
    exact ⟨_,⟨_,_,_,_,rfl,rfl,active,off⟩,(m _ _ _ _ active inside pair).mpr yes⟩

private theorem boundAligned (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (old : lt (quant x a) d) (new : lt (quant y c) d)
    (m : Relates L (Env.slots p d) v (Aligned (layout L p d) (under q x y)) a c) :
    Relates L (Env.slots p d) v (Aligned (layout L p d) q) (quant x a) (quant y c) := by
  have sub := Relates.negative g hd (carryAligned L p d (under q x y))
    (subLow old) (subLow new) m
  have projected := projectAligned (varLow old) (varLow new) sub
  have same : depth (quant x a) = depth (quant y c) := by rw [depthAll,depthAll,m.1]
  have enough := le_of_lt (affordable hd old)
  have low : le (S (depth a)) (depth (quant x a)) := by
    rw [depthAll]
    exact le_of_lt (lt_succ_self _)
  have result := (projected.weaken enough low).denied enough (carryAligned L p d q)
  refine ⟨same,result.same (fun h => g.atQuant old h) ?_⟩
  intro i j z h
  rw [same] at h ⊢
  rw [m.1]
  exact g.atQuant new h

private theorem related (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (values : Env.ByValue L p d v) (m : Match q a c) :
    lt a d → lt c d → Relates L (Env.slots p d) v (Aligned (layout L p d) q) a c := by
  induction m with
  | eq i j =>
    intro ha hc
    exact values.eqMatch ha hc (fun _ _ r => r _ _ i) (fun _ _ r => r _ _ j)
  | mem i j =>
    intro ha hc
    exact values.memMatch ha hc (fun _ _ r => r _ _ i) (fun _ _ r => r _ _ j)
  | neg m ih =>
    intro ha hc
    exact Relates.flip g hd (carryAligned L p d _) ha hc
      (ih (lt_trans (Height.negSmall _) ha) (lt_trans (Height.negSmall _) hc))
  | imp l r ih jh =>
    intro ha hc
    exact Relates.imply g hd (carryAligned L p d _) ha hc
      (ih (argL ha) (argL hc)) (jh (argR ha) (argR hc))
  | all body ih =>
    intro ha hc
    exact boundAligned g hd ha hc (ih (subLow ha) (subLow hc))

open LTF.B (Fm)

private theorem onFree (p : Fm) :
    ∀ (q : M → M → Prop),
      (∀ i, p.free i = true → q (num i) (num i)) →
      Match q (num p.code) (num p.code) := by
  induction p with
  | eq i j =>
    intro q agree
    have code : (num (Fm.eq i j).code : M) = equal (num i) (num j) := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code]
    exact .eq (agree i (by simp [Fm.free])) (agree j (by simp [Fm.free]))
  | mem i j =>
    intro q agree
    have code : (num (Fm.mem i j).code : M) = LTF.H.pack 1 [num i,num j] := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code]
    exact .mem (agree i (by simp [Fm.free])) (agree j (by simp [Fm.free]))
  | neg p ih =>
    intro q agree
    have code : (num (Fm.neg p).code : M) = opposite (num p.code) := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code]
    exact .neg (ih q agree)
  | imp p r ih jh =>
    intro q agree
    have code : (num (Fm.imp p r).code : M) = arrow (num p.code) (num r.code) := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code]
    exact .imp (ih q (fun i h => agree i (by simp [Fm.free,h])))
      (jh q (fun i h => agree i (by simp [Fm.free,h])))
  | all i p ih =>
    intro q agree
    have code : (num (Fm.all i p).code : M) = quant (num i) (num p.code) := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code]
    apply Match.all
    apply ih _
    intro j h
    by_cases e : j = i
    · rw [e]
      exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨fun a => e (num_inj.mp a),fun a => e (num_inj.mp a),agree j (by simp [Fm.free,e,h])⟩


theorem agree (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (values : Env.ByValue L p d v) (f : B.Fm) (code : a = num f.code)
    (low : lt a d) (w u : Point L (Env.slots p d))
    (time : w.time = u.time) (col : w.col = u.col)
    (reads : ∀ i, f.free i = true → ∀ z, Env.At d b w.arg (num i) z ↔
      Env.At d b u.arg (num i) z) :
    (tests L (Env.slots p d) v hd a).pos w ↔ (tests L (Env.slots p d) v hd a).pos u := by
  let Q := fun x y : M => ∃ i, f.free i = true ∧ x = num i ∧ y = num i
  have matchF : Match Q a a := by
    rw [code]
    exact onFree f Q (fun i h => ⟨i,h,rfl,rfl⟩)
  have m := related g hd values matchF low low
  have pair : Aligned (layout L p d) Q w.arg u.arg := by
    rintro _ _ ⟨i,h,rfl,rfl⟩
    exact reads i h
  obtain ⟨j,row,src⟩ := w.src
  have dst : u.col = image T j (L.col u.time) := by rw [← col,← time,src]
  have first := w.active (le_of_lt (affordable hd low)) row src
  have last := u.active (le_of_lt (affordable hd low)) row dst
  refine (g.pos hd low w row src).trans (Iff.trans ?_ (g.pos hd low u row dst).symm)
  rw [← time] at last ⊢
  exact m.2 _ _ _ _ first last pair

#print axioms agree
end LTF.TOP3.Command.Charge.Binary
