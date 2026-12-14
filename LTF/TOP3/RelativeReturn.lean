import LTF.TOP3.RelativeSlice

/-! Transfer a positive reading at a future column to a row of the
stored column. Only the old parameters have to be fixed by that row.
The queried value is handled separately. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X r R d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {F G D : M → M} {A : Prefix P r} {U : M → Prop}

structure Return (T : Table s t) (h H R j q k : M) (F G : M → M) : Prop where
  prior : Row T h j
  edge : Edge T h H (image T j F) G
  row : Row T h q
  comp : Compose T q j k
  low : lt (T.action q (G R)) s
  witness : Witness T R (image T j F) G q

theorem returning (w : Row T h j) (a : Edge T h H (image T j F) G) (hr : lt R H) :
    ∃ q k, Return T h H R j q k F G := by
  obtain ⟨q,z⟩ := a.atPos R hr
  obtain ⟨k,e⟩ := compose T q j
  have u : Row T h q :=
    ⟨z.row.small,fun i di => z.row.fix i (lt_of_lt_of_le di a.src.start)⟩
  exact ⟨q,k,w,a,u,e,lt_of_le_of_lt z.guard (a.dst.bound (succ_le_of_lt hr)),z⟩

namespace Return
variable (a : Return T h H R j q k F G)
include a

theorem agree (n : M) (hn : le n R) : image T k F n = G n :=
  (a.comp.action _).trans (a.witness.agree n hn)

theorem small (hr : le R H) : lt (T.action k (F H)) s := by
  rw [a.comp.action]
  exact lt_of_le_of_lt (T.act_mono (le_of_lt (a.edge.before (le_refl _) hr))) a.low

theorem earlier (ok : P.ok (F (num 0)) x) :
    P.push k x = P.push j x := by
  have m : lt (T.action k (F (num 0))) s := by
    change lt (image T k F (num 0)) s
    rw [a.agree _ (zero_le _)]
    exact a.edge.dst.bound (zero_le _)
  rw [← P.mul ok a.row a.prior a.comp m]
  exact P.fixed (P.valid ok a.prior (a.edge.src.bound (zero_le _))) a.witness.row

theorem recover (hr : le R H) (b : le r R)
    (ok : P.ok (G (num 0)) x) (yes : A.holds x G) : slice A F H k x := by
  have f := a.edge.src.map (show lt (T.action q (image T j F H)) s by
    have g := a.small hr
    rw [a.comp.action] at g
    exact g)
  rw [← a.comp.image_eq] at f
  refine ⟨a.comp.row a.row a.prior,f.top,?_,A.congr (a.edge.dst.cut (le_trans b hr))
    (f.cut (le_trans b hr)) ok (fun i hi => (a.agree i (le_trans hi b)).symm) yes⟩
  change P.ok (image T k F (num 0)) x
  rw [a.agree _ (zero_le _)]
  exact ok

end Return

#print axioms Return.recover
end LTF.TOP3.Command.Relative
