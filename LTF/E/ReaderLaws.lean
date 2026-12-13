import LTF.E.Reading
import LTF.E.Forward

namespace LTF.E
open Laver Laver.Columns

variable {s H b r N j k u : Nat} {B T U F V : Col} {D X : Type}
  {d : Source D} {x y : X}
  {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
  {G : D × X × X → Col → Prop} {cut : X → Nat} {pre : Nat → X → X → Prop}

/-- A changed row name may be visible in the data even when none of the
query answers change. -/
theorem read_fixed (v : Source.Valid M b d) (hj : Row s (B H+1) j)
    (hu : u ≤ s) (hf : Fix s j u) (hm : d.PO b < u) (hx : L.ok (T 0) x) :
    Read M L b N G (d.shift M j) x y T ↔ Read M L b N G d x y T := by
  have ho := Nat.lt_trans v.before hm
  have hc := Nat.lt_trans v.cut ho
  have ha := Nat.lt_of_lt_of_le v.sep (v.right.mono (Nat.zero_le _) (Nat.le_refl _))
  constructor
  · exact read_back v hj (fun i hi => hf i (Nat.lt_trans hi hc))
  intro p
  obtain ⟨w,A,C,S,a,g⟩ := p
  refine ⟨w,A,C,S,⟨a.row,?_,a.base,a.old,a.skip,a.edges,a.last,?_,?_,a.head⟩,?_⟩
  · simp only [Source.shift,hf _ hc]; exact a.fix
  · intro i hi
    have h := Nat.lt_of_le_of_lt (v.left.mono hi (Nat.le_refl _)) (Nat.lt_trans ha hm)
    simp only [Source.shift,image,hf _ h,a.left i hi]
  · intro i hi
    have h := Nat.lt_of_le_of_lt (v.right.mono hi (Nat.le_refl _)) hm
    simp only [Source.shift,image,hf _ h,a.right i hi]
  · have h₀ := Nat.lt_of_le_of_lt (v.right.mono (Nat.zero_le _) (Nat.le_refl _)) hm
    have hz := a.skip.dst.lt (Nat.zero_le _)
    have hw : act s w (d.PO 0) ≤ S 0 0 := Nat.le_trans
      (Nat.le_of_eq (a.right 0 (Nat.zero_le _))) (Nat.le_of_lt
        (a.skip.before (Nat.zero_le _) (Nat.zero_le _)))
    have eq := L.replaceRow hx v.left.base hj v.row a.row hu hf ho h₀
      (v.sync _ (Nat.zero_le _)) (Nat.le_of_eq a.start.symm) hw hz
    have ep := M.fixed v.param hj (fun i hi => hf i (Nat.lt_trans hi ho))
      (Nat.le_of_eq (hf _ ho)) (v.left.lt (Nat.zero_le _))
    simp only [Source.shift, hf _ ho, ep, M.unit v.param, eq]
    exact g

theorem read_fixed_after (v : Source.Valid M b d) (hj : Row s (B H+1) j)
    (hk : Row s (B H+1) k) (hu : u ≤ s) (hf : Fix s j u)
    (hm : d.PO b < u) (hs : act s k (d.PO b) < s) (hx : L.ok (T 0) x) :
    Read M L b N G ((d.shift M j).shift M k) x y T ↔
      Read M L b N G (d.shift M k) x y T := by
  have t := v.map hk hs
  have a : act s k (act s j (d.PO b)) < s := by rwa [hf _ hm]
  have z : act s (table s k j) (act s k (d.PO b)) < s := by rwa [act_intertwine]
  rw [v.compose hj hk a, ← comp_intertwine, ← v.compose hk (hk.lift hj v.left.base) z]
  exact read_fixed t (hk.lift hj v.left.base) (act_le _ _ _) (fix_lift hu hf k)
    (act_strict hs hm) hx

theorem read_mono {x' y' : X} (v : Source.Valid M b d) (hr : r ≤ H)
    (o : SlotOrder L cut pre) (mono : InputMono M L r pre G)
    (hx : L.ok (T 0) x) (hy : L.ok (T 0) y) (hx' : L.ok (T 0) x') (hy' : L.ok (T 0) y')
    (ex : pre (T 0) x x') (ey : pre (T 0) y y')
    (p : Read M L b N G d x y T) : Read M L b N G d x' y' T := by
  obtain ⟨w,A,C,S,a,g⟩ := p
  have f := frontOf a.run.first
  have z := f.lt (Nat.zero_le _)
  have hv := Nat.le_of_lt (Nat.lt_trans a.gap z)
  have hw := Nat.le_trans (Nat.le_of_eq a.start) (Nat.le_of_lt a.gap)
  have hj := a.row.lift v.row f.base
  have hxt := Nat.le_of_lt (a.input v)
  have hyt := Nat.le_trans (Nat.le_of_eq (act_zero hv)) (Nat.le_of_lt a.gap)
  refine ⟨w,A,C,S,a,?_⟩
  exact mono (f.cut hr) (M.valid v.param a.row hw z) (L.valid hx hj hxt z)
    (L.valid hy (Row.id f.base) hyt z) (L.valid hx' hj hxt z)
    (L.valid hy' (Row.id f.base) hyt z) (o.mono hx hx' ex hj hxt z)
    (o.mono hy hy' ey (Row.id f.base) hyt z) g

def Refuse (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b N : Nat)
    (G : D × X × X → Col → Prop) (d : Source D) (x y : X) (T : Col) : Prop :=
  ∀ j, Row s (B H+1) j → act s j (T 3) < s →
    ¬ Read M L b N G (d.shift M j) (L.push j (act s j (T 0)) x)
      (L.push j (act s j (T 0)) y) (image s j T)

/-- The reading obtained at V contradicts a refusal at T. No inverse for
the old synchronized row is used. -/
theorem refuse_earlier (v : Source.Valid M b d) (hH : 3 ≤ H) (h : Edge s H T V)
    (hr : d.PO b < T 0) (hx : L.ok (T 0) x) (hy : L.ok (T 0) y)
    (k : Refuse M L b N G d x y T)
    (p : Read M L b N G d (L.push 0 (V 0) x) (L.push 0 (V 0) y) V) : False := by
  obtain ⟨q,w⟩ := h.atPos 2 hH
  have hq : Row s (B H+1) q := ⟨w.small,fun i hi =>
    w.fix i (Nat.lt_trans (Nat.lt_of_lt_of_le hi v.right.start)
      (Nat.lt_of_le_of_lt (v.right.mono (Nat.zero_le _) (Nat.le_refl _)) hr))⟩
  have q₀ := w.agree 0 (Nat.zero_le _)
  have tv := Nat.le_of_lt (h.before (Nat.zero_le _) (Nat.zero_le _))
  have vs := h.dst.lt (Nat.zero_le _)
  have qt : act s q (T 3) < s := Nat.lt_of_le_of_lt (act_mono
    (Nat.le_of_lt (h.before hH (by omega : 2 ≤ H)))) (Nat.lt_of_le_of_lt w.guard (h.dst.lt hH))
  have clash := k q hq qt
  rw [q₀,L.fixed hx hq w.fix (Nat.le_of_eq q₀) vs,
    L.fixed hy hq w.fix (Nat.le_of_eq q₀) vs] at clash
  apply clash
  apply read_raise (T := V) (fun i hi => (w.agree _ (by omega)).symm)
    (Nat.le_of_eq (w.agree 2 (by omega)).symm)
  exact (read_fixed v hq (Nat.le_of_lt (h.src.lt (Nat.zero_le _))) w.fix hr
    (L.extOk hx v.left.base tv vs)).mpr p

theorem forward_clash {Z : Nat → Col} (v : Source.Valid M b d)
    (hb : 2 ≤ b) (hH : b < H) (hr : r ≤ H) (base : Edge s H B d.O)
    (old : Edge s H d.O d.PO) (gap : Edge s H d.PO U) (step : Edge s H U (Z 0))
    (edges : ∀ i, i < N → Edge s H (Z i) (Z (i+1)))
    (finish : Edge s H (Z N) F) (next : Edge s H F V)
    (now : act s d.P (U 0) = Z 0 0)
    (o : SlotOrder L cut pre) (test : Test (M.prod (L.prod L)) r G)
    (mono : InputMono M L r pre G)
    (hx : L.ok (U 0) x) (hy : L.ok (U 0) y) (cx : cut x < d.O 0) (cy : cut y < d.O 0)
    (g : G (M.push 0 (Z 0 0) d.p, L.push d.P (Z 0 0) x, L.push 0 (Z 0 0) y) (Z 0))
    (k : Refuse M L b N G d (L.push 0 (Z 0 0) x) (L.push 0 (Z 0 0) y) (Z 0)) :
    False := by
  obtain ⟨q,l,a⟩ := bridgeForward (by omega) hH old gap step edges finish next
    (v.sync _ (Nat.zero_le _)) now
  have late : Edge s H (Z 0) F := by
    by_cases hN : N = 0
    · subst N; exact finish
    exact (Edge.along edges (show 0 < N by omega) (Nat.le_refl _)).trans finish
  have e := late.trans next
  have ut := Nat.le_of_lt (step.before (Nat.zero_le _) (Nat.zero_le _))
  have tv := Nat.le_of_lt (e.before (Nat.zero_le _) (Nat.zero_le _))
  have ts := step.dst.lt (Nat.zero_le _)
  have vs := next.dst.lt (Nat.zero_le _)
  have hh := v.left.base
  have t := a.guard old gap step late next v.left.start v.row now hr o test mono
    v.param hx hy cx cy g
  apply refuse_earlier v (by omega) e
    ((gap.trans step).before (Nat.le_of_lt hH) (Nat.zero_le _))
    (L.extOk hx hh ut ts) (L.extOk hy hh ut ts) k
  let w := comp s l q
  have hw : Row s (B H+1) w := ⟨comp_lt _ _ _,fun i hi =>
    a.fix _ (Nat.lt_of_lt_of_le hi v.left.start)⟩
  have vis : Visit s H b N B d V w (image s w d.O) (image s w d.PO)
      (fun i => image s w (Z i)) :=
    ⟨hw,fun i hi => a.fix _ (Nat.lt_trans hi v.cut), mapBase base hw a.old.src.top,
      a.old,a.skip,a.edges,a.last,fun _ _ => rfl,fun _ _ => rfl,fun i hi => a.head _ hi⟩
  refine ⟨_,_,_,_,vis,?_⟩
  have vz := Nat.le_of_lt vis.gap
  have zs := vis.skip.dst.lt (Nat.zero_le _)
  rw [L.extend hx hh (Row.id hh) (by rw [act_zero (by omega : U 0 ≤ s)]; exact ut)
      ts tv vs, L.extend hy hh (Row.id hh) (by rw [act_zero (by omega : U 0 ≤ s)]; exact ut)
      ts tv vs, L.extend hy hh (Row.id hh) (by rw [act_zero (by omega : U 0 ≤ s)]; omega)
      vs vz zs]
  exact t

end LTF.E
