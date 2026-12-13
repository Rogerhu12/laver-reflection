import LTF.E.Compression
import LTF.E.Rows

/-! A source is fixed before either input is available. The reader uses only
the two old prefixes, a row, the parameters and a cut. This file treats the
in-range branch. The test on the two input cells is separate. -/
namespace LTF.E
open Laver Laver.Columns

structure Source (D : Type) where
  O : Col
  PO : Col
  P : Nat
  p : D
  c : Nat

variable {s h H b r N j w : Nat} {B A C T U : Col} {S : Nat → Col} {D X : Type}
  {d : Source D} {x y : X}

namespace Source

def shift (d : Source D) (M : Slots s h D) (j : Nat) : Source D :=
  ⟨image s j d.O, image s j d.PO, table s j d.P,
   M.push j (act s j (d.O 0)) d.p, act s j d.c⟩

structure Valid (M : Slots s h D) (b : Nat) (d : Source D) : Prop where
  left : Front s h b d.O
  right : Front s h b d.PO
  sep : d.O b < d.PO 0
  row : Row s h d.P
  sync : ∀ i, i ≤ b → act s d.P (d.O i) = d.PO i
  param : M.ok (d.O 0) d.p
  cut : d.c < d.O 0

variable {M : Slots s h D}

theorem Valid.before (v : Valid M b d) : d.O 0 < d.PO b :=
  Nat.lt_of_le_of_lt (v.left.mono (Nat.zero_le _) (Nat.le_refl _))
    (Nat.lt_of_lt_of_le v.sep (v.right.mono (Nat.zero_le _) (Nat.le_refl _)))

theorem Valid.map (v : Valid M b d) (hj : Row s h j) (ht : act s j (d.PO b) < s) :
    Valid M b (d.shift M j) := by
  have a := Nat.lt_of_le_of_lt (act_mono (Nat.le_trans (Nat.le_of_lt v.sep)
    (v.right.mono (Nat.zero_le _) (Nat.le_refl _)))) ht
  have a₀ : act s j (d.O 0) < s := (v.left.map a).lt (Nat.zero_le _)
  refine ⟨v.left.map a,v.right.map ht,act_strict a v.sep,hj.lift v.row v.left.base,
    ?_,M.valid v.param hj (Nat.le_refl _) a₀,?_⟩
  · intro i hi; simp only [shift,image,act_intertwine,v.sync i hi]
  · exact act_strict (Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt v.cut)) a₀) v.cut

theorem Valid.compose {k : Nat} (v : Valid M b d) (hj : Row s h j)
    (hk : Row s h k) (ht : act s k (act s j (d.PO b)) < s) :
    (d.shift M j).shift M k = d.shift M (comp s k j) := by
  have h₀ := Nat.lt_of_le_of_lt (act_mono (act_mono (Nat.le_of_lt v.before))) ht
  have h₁ := Nat.lt_of_le_of_lt (act_ge (act_le _ _ _) k) h₀
  simp only [shift,image_comp,comp_table,act_comp,image,
    M.mul v.param hj (Nat.le_refl _) h₁ hk (Nat.le_refl _) h₀]

end Source

/-- Geometric data of a candidate read at a two-input query. -/
structure Visit (s H b N : Nat) (B : Col) (d : Source D) (T : Col)
    (w : Nat) (A C : Col) (S : Nat → Col) : Prop where
  row : Row s (B H+1) w
  fix : Fix s w d.c
  base : Edge s H B A
  old : Edge s H A C
  skip : Edge s H C (S 0)
  edges : ∀ i, i < N → Edge s H (S i) (S (i+1))
  last : S N H < T 2
  left : ∀ i, i ≤ b → act s w (d.O i) = A i
  right : ∀ i, i ≤ b → act s w (d.PO i) = C i
  head : ∀ i, i ≤ 1 → A i = T i

variable {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
  {G : D × X × X → Col → Prop}

def Read (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b N : Nat)
    (G : D × X × X → Col → Prop) (d : Source D) (x y : X) (T : Col) : Prop :=
  ∃ w A C S, Visit s H b N B d T w A C S ∧
    G (M.push w (S 0 0) d.p, L.push (table s w d.P) (S 0 0) x,
       L.push 0 (S 0 0) y) (S 0)

namespace Visit

theorem run (a : Visit s H b N B d T w A C S) : Run s H B N S :=
  ⟨(a.base.trans a.old).trans a.skip, a.edges⟩

theorem start (a : Visit s H b N B d T w A C S) : act s w (d.O 0) = T 0 :=
  (a.left 0 (Nat.zero_le _)).trans (a.head 0 (Nat.zero_le _))

theorem gap (a : Visit s H b N B d T w A C S) : T 0 < S 0 0 := by
  rw [← a.head 0 (Nat.zero_le _)]
  exact (a.old.trans a.skip).before (Nat.zero_le _) (Nat.zero_le _)

theorem input (a : Visit s H b N B d T w A C S) (v : Source.Valid M b d) :
    act s (table s w d.P) (T 0) < S 0 0 := by
  rw [← a.start, act_intertwine, v.sync 0 (Nat.zero_le _), a.right 0 (Nat.zero_le _)]
  exact a.skip.before (Nat.zero_le _) (Nat.zero_le _)

theorem map (a : Visit s H b N B d T w A C S) (v : Source.Valid M b d)
    (hj : Row s (B H+1) j) (ht : act s j (T 2) < s) :
    Visit s H b N B (d.shift M j) (image s j T) (table s j w) (image s j A)
      (image s j C) (fun i => image s j (S i)) := by
  have hs := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt a.last)) ht
  have h₀ := a.run.bound hs (Nat.zero_le _) (Nat.le_refl _)
  have hc := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt
    (a.skip.before (Nat.le_refl _) (Nat.le_refl _)))) h₀
  have ha := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt
    (a.old.before (Nat.le_refl _) (Nat.le_refl _)))) hc
  refine ⟨hj.lift a.row v.left.base,fix_lift
    (Nat.le_of_lt (Nat.lt_trans v.cut (v.left.lt (Nat.zero_le _)))) a.fix j,
    mapBase a.base hj ha, a.old.map hc, a.skip.map h₀, (a.run.map hj hs).edges,
    act_strict hs a.last,?_,?_,?_⟩
  · intro i hi; simp only [Source.shift,image,act_intertwine,a.left i hi]
  · intro i hi; simp only [Source.shift,image,act_intertwine,a.right i hi]
  · intro i hi; simp only [image,a.head i hi]

end Visit

theorem read_raise (e : ∀ i, i < 2 → T i = U i) (hl : T 2 ≤ U 2)
    (p : Read M L b N G d x y T) : Read M L b N G d x y U := by
  obtain ⟨w,A,C,S,a,g⟩ := p
  exact ⟨w,A,C,S,⟨a.row,a.fix,a.base,a.old,a.skip,a.edges,
    Nat.lt_of_lt_of_le a.last hl,a.left,a.right,
    fun i hi => (a.head i hi).trans (e i (by omega))⟩,g⟩

/-- Covariance is proved by mapping the witness chain. Only the guard on
ordinary parameters and inputs is required to be a test. -/
theorem read_move (test : Test (M.prod (L.prod L)) r G) (hr : r ≤ H)
    (v : Source.Valid M b d) (ht : Front s (B H+1) 2 T)
    (hx : L.ok (T 0) x) (hy : L.ok (T 0) y) (hj : Row s (B H+1) j)
    (htj : act s j (T 2) < s) (p : Read M L b N G d x y T) :
    Read M L b N G (d.shift M j) (L.push j (act s j (T 0)) x)
      (L.push j (act s j (T 0)) y) (image s j T) := by
  obtain ⟨w,A,C,S,a,g⟩ := p
  have am := a.map v hj htj
  refine ⟨_,_,_,_,am,?_⟩
  have f := frontOf a.run.first
  have ht₀ := ht.lt (Nat.zero_le _)
  have hz := f.lt (Nat.zero_le _)
  have htz : T 0 ≤ S 0 0 := Nat.le_of_lt a.gap
  have hwo := Nat.le_trans (Nat.le_of_eq a.start) htz
  have hwp := Nat.le_of_lt (a.input v)
  have hh := ht.base
  have ho := a.row.lift v.row hh
  have z := test.move (x := (M.push w (S 0 0) d.p,
    L.push (table s w d.P) (S 0 0) x,L.push 0 (S 0 0) y)) (f.cut hr)
    ⟨M.valid v.param a.row hwo hz,L.valid hx ho hwp hz,L.extOk hy hh htz hz⟩
    hj (am.skip.dst.lt hr) g
  have jz : act s j (S 0 0) < s := am.skip.dst.lt (Nat.zero_le _)
  have jt : act s j (T 0) < s := (ht.map htj).lt (Nat.zero_le _)
  have jo := Nat.lt_of_le_of_lt (act_mono (Nat.le_trans
    (act_ge (Nat.le_of_lt (v.left.lt (Nat.zero_le _))) w) (Nat.le_of_eq a.start))) jt
  have jut : act s (table s j w) (act s j (d.O 0)) ≤ act s j (S 0 0) := by
    rw [act_intertwine]; exact act_mono hwo
  have jxt : act s (table s j (table s w d.P)) (act s j (T 0)) ≤ act s j (S 0 0) := by
    rw [act_intertwine]; exact act_mono hwp
  simp only [Slots.prod, L.afterExt hy hh htz hz hj (Nat.le_refl _) jz] at z
  simp only [Source.shift, image, ← ld s j w d.P,
    M.intertwine v.param hh hj a.row (Nat.le_refl _) jo hwo hz jut (Nat.le_refl _) jz,
    L.intertwine hx hh hj ho (Nat.le_refl _) jt hwp hz jxt (Nat.le_refl _) jz,
    L.extend hy hh hj (Nat.le_refl _) jt (act_mono htz) jz]
  exact z

/-- Descent uses wj as witness at precisely the same two new inputs. -/
theorem read_back (v : Source.Valid M b d) (hj : Row s (B H+1) j)
    (hf : Fix s j d.c) (p : Read M L b N G (d.shift M j) x y T) :
    Read M L b N G d x y T := by
  obtain ⟨w,A,C,S,a,g⟩ := p
  have hjo : act s j (d.O 0) < s := by
    have h := a.left 0 (Nat.zero_le _)
    change act s w (act s j (d.O 0)) = A 0 at h
    exact Nat.lt_of_le_of_lt (Nat.le_trans (act_ge (act_le _ _ _) w)
      (Nat.le_of_eq h)) (a.old.src.lt (Nat.zero_le _))
  have hc : d.c ≤ act s j d.c :=
    act_ge (Nat.le_of_lt (Nat.lt_trans v.cut (v.left.lt (Nat.zero_le _)))) j
  refine ⟨comp s w j,A,C,S,⟨a.row.comp hj,?_,a.base,a.old,a.skip,a.edges,a.last,?_,?_,a.head⟩,?_⟩
  · intro i hi
    rw [act_comp,hf i hi,a.fix i (Nat.lt_of_lt_of_le hi hc)]
  · intro i hi; rw [act_comp]; exact a.left i hi
  · intro i hi; rw [act_comp]; exact a.right i hi
  · have hw : act s w (act s j (d.O 0)) ≤ S 0 0 :=
      Nat.le_trans (Nat.le_of_eq a.start) (Nat.le_of_lt a.gap)
    simp only [Source.shift, M.mul v.param hj (Nat.le_refl _) hjo a.row hw
      (a.skip.dst.lt (Nat.zero_le _))] at g
    rw [comp_table]; exact g

end LTF.E
