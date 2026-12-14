import LTF.TOP3.OrbitTable

/-! A version of the equations that exposes one common action on
several assignments. It is unnecessary to choose arithmetic Skolem
functions for row composition. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l r i j x a b c v d : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {e : Edit P} {atom : M → M → Prop}

def ByRow (L : Series T h H l) (P : Slots T h M) (r i j x : M)
    (U : M → M → Prop) :=
  ∀ q, Row T h q → ∀ k, Compose T q j k → lt (T.action k (L.col i r)) s →
    ¬ U k (P.push q x)

theorem Rep.byRow {A : Prefix P r} {U : M → Prop} (a : Rep L A U)
    (hr : le (S r) H) (f : Active L P (S r) i j x) :
    Denied L P (S r) U (addr i j x) ↔
      ByRow L P (S r) i j x (fun k y => U (addr i k y)) := by
  rw [a.deny hr f]
  have lo := le_of_lt (lt_succ_self r)
  constructor
  · intro no q hq k comp m hit
    rw [comp.action] at m
    have af := f.move hr hq m comp
    have yes := (a (af.cut hr lo)).mp hit
    rw [comp.image_eq] at yes
    exact no q hq m yes
  · intro no q hq m hit
    obtain ⟨k,comp⟩ := compose T q j
    have af := f.move hr hq m comp
    apply no q hq k comp af.2.2.1
    apply (a (af.cut hr lo)).mpr
    rw [comp.image_eq]
    exact hit

noncomputable def bothRank (a b : M) := S (add (depth a) (depth b))

theorem leftRank (a b : M) : le (depth a) (bothRank a b) :=
  le_trans (le_add_right _ _) (le_of_lt (lt_succ_self _))

theorem rightRank (a b : M) : le (S (depth b)) (bothRank a b) :=
  Wire.succMono (le_add_left _ _)

theorem aboveBoth (hd : lt d H) (hc : lt (arrow a b) d) : lt (bothRank a b) H := by
  have h := affordable hd hc
  rw [depthImp] at h
  exact lt_trans (lt_succ_self _) h

namespace Good
variable (g : Good L e atom v d)
include g

theorem negBy (hd : lt d H) (hc : lt c d) (f : Active L P (S (depth c)) i j x) :
    Neg v c (addr i j x) ↔
      ByRow L P (S (depth c)) i j x (fun k y => Pos v c (addr i k y)) :=
  (g.neg hc f).trans ((g.rep hd hc).byRow (succ_le_of_lt (affordable hd hc)) f)

theorem arrowBy (hd : lt d H) (hc : lt (arrow a b) d)
    (f : Active L P (depth (arrow a b)) i j x) :
    Pos v (arrow a b) (addr i j x) ↔
      ByRow L P (depth (arrow a b)) i j x
        (fun k y => Pos v a (addr i k y) ∧ Neg v b (addr i k y)) := by
  rw [g.atArrow hc f,depthImp]
  rw [depthImp] at f
  have h := aboveBoth hd hc
  have p := (g.rep hd (lt_trans (Height.left a b) hc)).weaken (leftRank a b) (le_of_lt h)
  have q := (g.repNeg hd (lt_trans (Height.right a b) hc)).weaken (rightRank a b) (le_of_lt h)
  exact (p.both q).byRow (succ_le_of_lt h) f

theorem quantBy {u : M} (hd : lt d H) (hc : lt (quant u a) d)
    (f : Active L P (depth (quant u a)) i j x) :
    Pos v (quant u a) (addr i j x) ↔
      ByRow L P (depth (quant u a)) i j x (fun k z =>
        ∃ y, P.ok (T.action k (L.col i (num 0))) y ∧ e.alter u z y ∧ Neg v a (addr i k y)) := by
  rw [g.atQuant hc f,depthAll]
  rw [depthAll] at f
  have h := affordable hd hc
  rw [depthAll] at h
  have p := (g.repNeg hd (lt_trans (Height.sub u a) hc)).project e u
  rw [p.byRow (le_of_lt h) f]
  constructor
  · rintro bad q hq k comp sm ⟨y,ok,alt,hit⟩
    apply bad q hq k comp sm
    rw [comp.action] at sm
    have af := (f.move (le_of_lt h) hq sm comp).cut (le_of_lt h) (le_of_lt (lt_succ_self _))
    exact ⟨addr i k y,⟨i,k,_,y,rfl,rfl,⟨af.1,af.2.1,af.2.2.1,ok⟩,alt⟩,hit⟩
  · rintro bad q hq k comp sm ⟨_,⟨m,n,z,y,eq,rfl,a',alt⟩,hit⟩
    apply bad q hq k comp sm
    obtain ⟨rfl,rfl,ez⟩ := addr_inj eq
    rw [← ez] at alt
    exact ⟨y,a'.2.2.2,alt,hit⟩

end Good
#print axioms Good.quantBy
end LTF.TOP3.Command
