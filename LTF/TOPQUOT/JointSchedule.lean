import LTF.TOPNEAR.Realized
import LTF.TOPQUOT.JointDemand

/-! Each arithmetic schedule supplies initial and per-index observations.
The synchronized run itself pays the geometry, witnesses, logic,
axiom instances and these additional observations simultaneously. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.TOP3.Command LTF.DESCENT
open LTF.TOP3.Command.Heredity.Expiry
open LTF.TOP3.Command.Heredity (Graded)
open LTF.TOPJOIN (Site)
variable {M : Type} [Ops M] [IsPA M] {D bound : M}
  {Q : M → (M → Prop) → (M → Prop) → Prop}

def Charges (bound : M) (Q : M → (M → Prop) → (M → Prop) → Prop) :=
  ∀ {s t h H l X J z d k v : M} {T : E.Coded.PAQuery.Table s t}
    (sync : Synced T h H l X J) {P : Slots T h M} {raw : Tri M} {rank : M → M}
    {g : Graded P raw rank s} {p : Env.Finite P z} {hi : lt d H},
    Certified sync.toChain g p v d → Legal sync.toChain g p v hi →
    lt (num 1) h → lt k h → lt bound k → le (num Trial.supportCost) k →
    le (num 20) d → lt (S d) H → le (Trial.fresh k) d → le (pair (num 20) k) d →
    ∃ A : TOPJOIN.Extra sync.toChain.series (finite g p) d k v hi,
      ∀ {u} {w o last : Site sync.toChain.series (finite g p) d},
        Trial.Scored sync.toChain g p v hi k k u w.point o.point last.point →
        A.init o → (∀ i, lt i k → A.post i o) →
        Pinned.Step (num 1) w o → Pinned.Step k o last →
        ∃ f, Q k (bit u) (bit f)

theorem realize (paid : Charges bound Q) (D : M) : Realizes D bound Q := by
  intro s t h H l X J z d k v T sync P raw rank g p hi tbl logic pos height
    above budget base extra room width len
  obtain ⟨A,read⟩ := paid sync tbl logic pos height above budget base extra room width
  obtain ⟨u,w,o,last,sc,marks,init,post,step,tail⟩ :=
    TOPJOIN.scoredNear (D := D) (k := k) (n := k) sync tbl logic pos base extra room width len A
  obtain ⟨f,out⟩ := read (w := w) (o := o) (last := last) sc init post step tail
  exact ⟨u,f,scoredGround tbl logic pos height budget base sc,marks,out⟩

#print axioms realize
end LTF.TOPQUOT
