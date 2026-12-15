import LTF.CHOICE.Scope
import LTF.CHOICE.LiftCards

/-! A literal mark in a coordinate name suffices. The mark records a
check name whose second component is exactly the new prefix. Its
reading is therefore preserved by every stronger condition. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q : Poset r} {H : P.Cond → Prop}
  {b d k l i j c β x y u v n t : X} {S : Base r}

def Tag (S : Base r) (Q : Poset r) (cut i j p u x : X) :=
  ∃ n k e z a, Reads r p i n ∧ OP r u j k ∧ OP r k x e ∧
    Q.checkName S e = z ∧ Reads r cut p a ∧ Reads r n z a

theorem tagFormula (S : Base r) (Q : Poset r) (cut i j : X) :
    Formula₃ r (Tag S Q cut i j) := by
  intro Δ instScope p u x hp hu hx
  unfold Tag
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  have a := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hp))))
  have b := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hu))))
  have d := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hx))))
  exact .both (TypedPure.reads a (.param i) (.wk (.wk (.wk (.wk .top)))))
    (.both (TypedPure.op b (.param j) (.wk (.wk (.wk .top))))
      (.both (TypedPure.op (.wk (.wk (.wk .top))) d (.wk (.wk .top)))
        (.both (Q.checkDef S (.wk (.wk .top)) (.wk .top))
          (.both (TypedPure.reads (.param cut) a .top)
            (TypedPure.reads (.wk (.wk (.wk (.wk .top)))) (.wk .top) .top)))))

variable {π : Projection Q.order P.order} {cut : X}

structure Sound (S : Base r) (π : Projection Q.order P.order) (i : X) : Prop where
  single : ∀ p : P.Cond, ∀ n m, Reads r p.val i n → Reads r p.val i m → n = m
  legal : ∀ {G : Q.Cond → Prop} (C : Q.Context G) (p : P.Cond),
    ∀ n, Reads r p.val i n → Collapse.Compatible C.mem (C.eval n) (C.eval n)
  grows : ∀ (q p : P.Cond), P.order.le q p → Stock.Extends Q (π.down q) i q.val p.val

theorem Tag.read {G : Q.Cond → Prop} (C : Q.Context G) (a : Stored π cut) {p q : P.Cond}
    (b : Sound S π i) (h : Tag S Q cut i j p.val u x)
    (l : P.order.le q p) (v : G (π.down q)) :
    ∃ n k, Reads r q.val i n ∧ OP r u j k ∧
      Reads C.mem (C.eval n) (C.check S k) (C.check S x) := by
  obtain ⟨n,k,e,z,y,m,o,t,rfl,g,f⟩ := h
  rw [← (a p y).mp g] at f
  have w := C.gen.up (π.mono l) v
  have r' : C.mem (C.check S e) (C.eval n) :=
    (C.entries _ _).mpr ⟨_,_,w,f,rfl⟩
  obtain ⟨z,c,d⟩ := b.grows q p l C v n m _ r'
  exact ⟨z,k,c,o,_,d,(C.initial S).pair_up t⟩

theorem Sound.unique (b : Sound S π i) (a : Stored π cut) (w : Rich r) (p q t : P.Cond)
    (l : P.order.le t p) (m : P.order.le t q)
    (e : Tag S Q cut i j p.val u x) (g : Tag S Q cut i j q.val u y) : x = y := by
  obtain ⟨G,h,v⟩ := w Q (π.down t)
  let C : Q.Context G := ⟨S.rows,S.sep,h⟩
  obtain ⟨n,k,hn,o,r'⟩ := Tag.read C a b e l v
  obtain ⟨n',k',hn',o',r''⟩ := Tag.read C a b g m v
  rw [b.single t n' n hn' hn,S.pairEq o' o] at r''
  exact C.checkInject S x y (b.legal C t n hn _ _ _ r' r'')

#print axioms Sound.unique
end LTF.CHOICE.Lift
