import LTF.G.Adjacent
import LTF.G.TwoLevels

namespace LTF.G
open TwoLevels
variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {i : α → β} {n : Nat}

def RepresentsMem (r : α → α → Prop) (x y : α) := ∃ u, r u y ∧ Sim r u x

def interpret (r : α → α → Prop) (v : Fin n → α) : Frm n → Prop
  | .eqv k l => Sim r (v k) (v l)
  | .mem k l => RepresentsMem r (v k) (v l)
  | .neg p => ¬ interpret r v p
  | .imp p q => interpret r v p → interpret r v q
  | .all k p => ∀ x, W r x → interpret r (put v k x) p

namespace Level
variable (L : Level r)

theorem representsMem {x y : α} {hx : W r x} {hy : W r y} :
    RepresentsMem r x y ↔ L.mem (L.cls x hx) (L.cls y hy) := by
  constructor
  · rintro ⟨u,e,d⟩
    exact L.mem_cls.mpr ⟨u,hy.down e L.toRows,e,L.eq_cls.mpr d⟩
  · intro d
    obtain ⟨u,_,e,p⟩ := L.mem_cls.mp d
    exact ⟨u,e,L.eq_cls.mp p⟩

def Names (v : Fin n → α) (V : Fin n → L.World) :=
  ∀ j, ∃ h : W r (v j), L.cls (v j) h = V j

theorem update {v : Fin n → α} {V : Fin n → L.World} (h : L.Names v V)
    (k : Fin n) (x : α) (hx : W r x) : L.Names (put v k x) (put V k (L.cls x hx)) := by
  intro j
  by_cases e : j = k
  · subst j
    simp only [put, if_pos rfl]
    exact ⟨hx,rfl⟩
  · simp only [put, if_neg e]
    exact h j

theorem interpret_ok (p : Frm n) (v : Fin n → α) (V : Fin n → L.World)
    (h : L.Names v V) :
    interpret r v p ↔ eval L.mem (fun _ => True) V p := by
  induction p generalizing v V with
  | eqv k l =>
    obtain ⟨hk,a⟩ := h k
    obtain ⟨hl,b⟩ := h l
    rw [interpret,eval,← a,← b]
    exact L.eq_cls.symm
  | mem k l =>
    obtain ⟨hk,a⟩ := h k
    obtain ⟨hl,b⟩ := h l
    rw [interpret,eval,← a,← b]
    exact L.representsMem
  | neg p ih =>
    rw [interpret,eval,ih v V h]
  | imp p q ih jh =>
    rw [interpret,eval,ih v V h,jh v V h]
  | all k p ih =>
    rw [interpret,eval]
    constructor
    · intro f X _
      obtain ⟨x,hx,rfl⟩ := L.rep X
      exact (ih _ _ (L.update h k x hx)).mp (f x hx)
    · intro f x hx
      exact (ih _ _ (L.update h k x hx)).mpr (f _ True.intro)

theorem invariant (p : Frm n) (v w : Fin n → α) (V : Fin n → L.World)
    (hv : L.Names v V) (hw : L.Names w V) :
    interpret r v p ↔ interpret r w p :=
  (L.interpret_ok p v V hv).trans (L.interpret_ok p w V hw).symm

theorem schema (p : Frm n) (k : Fin n) (v : Fin n → α)
    (V : Fin n → L.World) (hv : L.Names v V)
    (cut : Slice r (fun x => W r x ∧ interpret r (put v k x) p)) (X : L.World) :
    Row L.mem (fun Z => L.mem Z X ∧ eval L.mem (fun _ => True) (put V k Z) p) := by
  apply L.separate
  intro b
  obtain ⟨t,ht⟩ := cut b
  refine ⟨t,fun x => (ht x).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨hx,d⟩
    exact ⟨hx,(L.interpret_ok p _ _ (L.update hv k x hx)).mp d⟩
  · rintro ⟨hx,d⟩
    exact ⟨hx,(L.interpret_ok p _ _ (L.update hv k x hx)).mpr d⟩

end Level
variable {L : Level r} {M : Level s}

theorem Lift.formula (J : Lift L M i) (p : Frm n) (v : Fin n → α)
    (V : Fin n → L.World) (hv : L.Names v V)
    (raw : interpret r v p ↔ interpret s (i ∘ v) p) :
    eval L.mem (fun _ => True) V p ↔ eval M.mem (fun _ => True) (J.map ∘ V) p := by
  have hm : M.Names (i ∘ v) (J.map ∘ V) := by
    intro j
    obtain ⟨h,e⟩ := hv j
    exact ⟨(J.good _).mp h, (J.map_cls _ h).symm.trans (congrArg J.map e)⟩
  exact (L.interpret_ok p v V hv).symm.trans (raw.trans (M.interpret_ok p _ _ hm))

theorem Adj.highCut (A : Adj L M i) (z : β) (hz : W s z)
    (cut : Slice r (fun u => W r u ∧ RepresentsMem s (i u) z)) :
    A.HighCut (M.cls z hz) := by
  intro b
  obtain ⟨t,ht⟩ := cut b
  refine ⟨t,fun x => (ht x).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨hx,p⟩
    exact ⟨hx,(M.representsMem (hx := (A.good x).mp hx) (hy := hz)).mp p⟩
  · rintro ⟨hx,p⟩
    exact ⟨hx,(M.representsMem (hx := (A.good x).mp hx) (hy := hz)).mpr p⟩

#check Level.interpret_ok
#check Level.schema
#print axioms Level.interpret_ok
#print axioms Lift.formula
#print axioms Adj.highCut
end LTF.G
