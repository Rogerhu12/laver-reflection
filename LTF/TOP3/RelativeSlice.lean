import LTF.TOP3.RelativeCode

/-! Read a prefix on all row images of a fixed source column. The
support is the last source coordinate, while admission of the tuple
uses the first. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X r R d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {F G D : M → M} {A : Prefix P r} {U : M → Prop}

def slice (A : Prefix P r) (F : M → M) (H j x : M) :=
  Row T h j ∧ lt (T.action j (F H)) s ∧ P.ok (T.action j (F (num 0))) x ∧
    A.holds x (image T j F)

private theorem slice_eq (a : Rep L A U) (hr : le r H)
    (hi : le i l) (w : Row T h v) :
    slice A (image T v (L.col i)) H = fun j x =>
      ∃ k, ChainRow T h j v k ∧ Active L P H i k x ∧ U (addr i k x) := by
  funext j x
  apply propext
  constructor
  · rintro ⟨row,sm,ok,test⟩
    obtain ⟨k,c⟩ := compose T j v
    have e : Active L P H i k x :=
      ⟨hi,c.row row w,by rw [c.action]; exact sm,by rw [c.action]; exact ok⟩
    refine ⟨k,chainRow row w c,e,(a (e.cut (le_refl _) hr)).mpr ?_⟩
    rw [c.image_eq]
    exact test
  · rintro ⟨k,⟨row,_,_,eq⟩,e,test⟩
    have same : image T k (L.col i) = image T j (image T v (L.col i)) :=
      funext fun n => eq.action _
    have f := e.front (le_refl _)
    have ok : P.ok (image T k (L.col i) (num 0)) x := e.2.2.2
    have yes := (a (e.cut (le_refl _) hr)).mp test
    rw [same] at f ok yes
    exact ⟨row,f.top,ok,yes⟩

theorem sliceDef (c : Chain T h H l X) (p : Env.Finite P b)
    (a : Rep c.series A U) (du : Definable U)
    (hr : le r H) (hi : le i l) (w : Row T h v) :
    Definable₂ (slice A (image T v (c.series.col i)) H) := by
  rw [slice_eq a hr hi w]
  unfold Definable₂ addr
  repeat' first
    | apply dpChainRow
    | apply app₄ (activeDef c p)
    | apply app₁ du
    | apply dp_ex
    | apply dp_and
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem familySlice (f : Front s h H F) (hr : le r H)
    (a : Definable₂ (slice A F H)) : Family P (F H) (slice A F H) where
  defin := a
  small := by
    rintro j x ⟨row,sm,ok,_⟩
    exact ⟨row,sm,P.extend ok ((f.map sm).mono (zero_le _) (le_refl _)) sm⟩
  congr := by
    rintro j k x _ row agree ⟨_,sm,ok,test⟩
    have sk := sm
    rw [agree.top] at sk
    have eq (n : M) (b : le n H) : image T j F n = image T k F n :=
      agree.atCoord _ (f.mono b (le_refl _))
    refine ⟨row,sk,?_,A.congr ((f.map sm).cut hr) ((f.map sk).cut hr) ok
      (fun n dn => eq n (le_trans dn hr)) test⟩
    rw [← agree.atCoord _ (f.mono (zero_le _) (le_refl _))]
    exact ok
  move := by
    rintro j q k x row c sk ⟨hj,sm,ok,test⟩
    have top : lt (T.action q (image T j F H)) s := by
      rw [c.action] at sk
      exact sk
    have b := (f.map sm).map top
    refine ⟨c.row row hj,sk,?_,?_⟩
    · rw [c.action]
      exact P.valid ok row (b.bound (zero_le _))
    · rw [c.image_eq]
      exact A.move ((f.map sm).cut hr) ok row (b.bound hr) test

theorem fromColumn {c : Chain T h H l X} (p : Env.Finite P b)
    (a : Rep c.series A U) (du : Definable U)
    (hr : le r H) (w : Point c.series P) :
    Family P (w.col H) (slice A w.col H) := by
  apply familySlice w.front hr
  obtain ⟨v,row,e⟩ := w.src
  rw [e]
  exact sliceDef c p a du hr w.bound row

#print axioms fromColumn
end LTF.TOP3.Command.Relative
