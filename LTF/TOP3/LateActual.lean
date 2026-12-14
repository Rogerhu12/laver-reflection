import LTF.TOP3.LateWalk
import LTF.TOP3.OrbitTrial

/-! Every positive-length input chain supplies short walks on its
own table. This uses the given height and a PA induction on the
number of discarded coordinates. -/
namespace LTF.TOP3.Command.Late
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X K r n m p j : M}
    {T : Table s t} {L : Series T h H l}

private theorem first (L : Series T h H l) (pos : lt (num 0) l)
    (a : le (S r) H) : ∃ i, Link L r (num 0) i := by
  have e := L.edge _ _ pos (le_refl l)
  have sh := cut e a
  have b := cut sh (le_of_lt (lt_succ_self r))
  obtain ⟨q,w⟩ := sh.atPos r (lt_succ_self _)
  have row : Row T h q :=
    ⟨w.row.small,fun i v => w.row.fix i (lt_of_lt_of_le v sh.src.start)⟩
  have small : lt (T.action q (L.col (num 0) r)) s := by
    rw [w.agree r (le_refl _)]
    exact b.dst.top
  have z : lt (T.action (num 0) (L.col (num 0) r)) s := by
    rw [T.atZero (le_of_lt b.src.top)]
    exact b.src.top
  refine ⟨q,Row.zero T sh.src.base,row,?_⟩
  have a' := changeLeft b (b.src.map z)
    (fun _ v => (T.atZero (le_of_lt (b.src.bound v))).symm)
  exact changeRight a' (b.src.map small) (fun i v => (w.agree i v).symm)

private theorem advance (a : Link L (S r) (num 0) j) :
    ∃ i, Link L r (num 0) i ∧ Link L r j i := by
  obtain ⟨q,u,f,g,_⟩ := turn a.2.2
  obtain ⟨i,x⟩ := compose T q j
  have ok := x.row u a.2.1
  have eq : vertex L i = image T q (vertex L j) := x.image_eq _
  refine ⟨i,⟨a.1,ok,?_⟩,⟨a.2.1,ok,?_⟩⟩
  · rw [eq]
    exact g
  rw [eq]
  exact f

private theorem lower (a : Link L r j m) (k : le K r) : Link L K j m :=
  ⟨a.1,a.2.1,cut a.2.2 k⟩

theorem supply (c : Chain T h H l X) (pos : lt (num 0) l)
    (room : le (add (S n) K) H) :
    ∃ j, Walk c.series K (S n) j := by
  let P := fun u => ∀ r, le K r → le (add (S u) r) H →
    ∃ j, Walk c.series K (S u) j ∧ (le r H ∧ Link c.series r (num 0) j)
  have d : Definable P := by
    have q := walkDef c K
    unfold Definable P
    repeat' first
      | apply dpLink c
      | apply app₂ q
      | apply dp_all
      | apply dp_imp
      | apply dp_ex
      | apply dp_and
      | apply dp_or
      | apply dp_eq
      | apply dp_lt
      | apply dt_var
      | apply dt_const
      | apply dt_add
  suffices P n by
    obtain ⟨j,g,_⟩ := this K (le_refl _) room
    exact ⟨j,g⟩
  apply induction_on n d
  · intro r k b
    rw [succ_add,zero_add] at b
    obtain ⟨i,a⟩ := first c.series pos b
    have h := le_trans (le_of_lt (lt_succ_self _)) b
    exact ⟨i,extend (start _ _) (le_trans k h) (lower a k),h,a⟩
  intro u ih r k b
  have h := le_trans (le_add_left _ _) b
  have t : le (add (S u) (S r)) H := by
    rw [add_succ,← succ_add]
    exact b
  obtain ⟨j,w,_,f⟩ := ih (S r) (le_trans k (le_of_lt (lt_succ_self _))) t
  obtain ⟨i,a,q⟩ := advance f
  exact ⟨i,extend w (le_trans k h) (lower q k),h,a⟩

/-- In particular, even the first column of the specified trial
has more than m steps left whenever m+1 coordinates are discarded. -/
theorem original (c : Synced T h H (S l) X p) (room : lt (add m K) H) :
    ∃ j, Walk c.toChain.series K (S m) j := by
  apply supply c.toChain (zero_lt_succ l)
  rw [succ_add]
  exact succ_le_of_lt room

#print axioms original
end LTF.TOP3.Command.Late
