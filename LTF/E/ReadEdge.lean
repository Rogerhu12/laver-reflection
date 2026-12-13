import LTF.E.ReaderLaws

/-! Transporting readings and their refusals at fixed origin. The action
on an arbitrary input is its extension along the edge. -/

namespace LTF.E
open Laver Laver.Columns

variable {s H b r N j u : Nat} {B S T : Col} {D X : Type}
  {d : Source D} {x y : X}
  {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
  {G : D × X × X → Col → Prop}

theorem refuse_raise (e : ∀ i, i < 3 → S i = T i) (le : S 3 ≤ T 3)
    (p : Refuse M L b N G d x y S) : Refuse M L b N G d x y T := by
  intro k hk ht a
  have h := p k hk (Nat.lt_of_le_of_lt (act_mono le) ht)
  rw [e 0 (by decide)] at h
  exact h (read_raise (fun i hi => by unfold image; rw [e i (by omega)])
    (by unfold image; rw [e 2 (by decide)]; exact Nat.le_refl _) a)

theorem refuse_move (v : Source.Valid M b d) (ft : Front s (B H+1) 3 T)
    (hs : d.PO b < T 0) (hx : L.ok (T 0) x) (hy : L.ok (T 0) y)
    (hj : Row s (B H+1) j) (ht : act s j (T 3) < s) (p : Refuse M L b N G d x y T) :
    Refuse M L b N G (d.shift M j) (L.push j (act s j (T 0)) x)
      (L.push j (act s j (T 0)) y) (image s j T) := by
  intro k hk hkt
  have fj := ft.map ht
  have j₀ := fj.lt (Nat.zero_le _)
  have kj₀ := (fj.map hkt).lt (Nat.zero_le _)
  have hkj := Nat.lt_of_le_of_lt (act_mono (act_mono (Nat.le_of_lt hs))) kj₀
  have bound : act s (comp s k j) (T 3) < s := by rw [act_comp]; exact hkt
  have no := p _ (hk.comp hj) bound
  rw [← v.compose hj hk hkj,image_comp,act_comp] at no
  rw [show image s j T 0 = act s j (T 0) from rfl,L.mul hx hj (Nat.le_refl _) j₀ hk (Nat.le_refl _) kj₀,
    L.mul hy hj (Nat.le_refl _) j₀ hk (Nat.le_refl _) kj₀]
  exact no

theorem refuse_fixed (v : Source.Valid M b d) (ft : Front s (B H+1) 3 T)
    (hs : d.PO b < T 0) (hx : L.ok (T 0) x) (hj : Row s (B H+1) j)
    (hu : u ≤ s) (hf : Fix s j u) (hm : d.PO b < u) :
    Refuse M L b N G (d.shift M j) x y T ↔ Refuse M L b N G d x y T := by
  have aux {k} (hk : Row s (B H+1) k) (ht : act s k (T 3) < s) :
      Read M L b N G ((d.shift M j).shift M k) (L.push k (act s k (T 0)) x)
          (L.push k (act s k (T 0)) y) (image s k T) ↔
        Read M L b N G (d.shift M k) (L.push k (act s k (T 0)) x)
          (L.push k (act s k (T 0)) y) (image s k T) := by
    have k₀ := (ft.map ht).lt (Nat.zero_le _)
    exact read_fixed_after v hj hk hu hf hm
      (Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt hs)) k₀)
      (L.valid hx hk (Nat.le_refl _) k₀)
  exact ⟨fun p k hk ht a => p k hk ht ((aux hk ht).mpr a),
    fun p k hk ht a => p k hk ht ((aux hk ht).mp a)⟩

private theorem transportRow (v : Source.Valid M b d) (hH : r+1 ≤ H)
    (e : Edge s H S T) (hs : d.PO b < S 0) :
    ∃ q, Row s (B H+1) q ∧ Witness s r S T q ∧ act s q (S (r+1)) ≤ T (r+1) := by
  obtain ⟨q,w⟩ := e.atPos r hH
  have gap := e.before hH (Nat.le_of_lt hH)
  have base := Nat.le_trans v.right.start (v.right.mono (Nat.zero_le _) (Nat.le_refl _))
  exact ⟨q,⟨w.small,fun i hi => w.fix i (Nat.lt_trans (Nat.lt_of_lt_of_le hi base) hs)⟩,
    w,Nat.le_trans (act_mono (Nat.le_of_lt gap)) w.guard⟩

private theorem sourceFront (v : Source.Valid M b d) (hr : r ≤ H) (g : Good s H S)
    (hs : d.PO b < S 0) : Front s (B H+1) r S :=
  ⟨g.cut hr,Nat.le_trans v.right.start (Nat.le_trans
    (v.right.mono (Nat.zero_le _) (Nat.le_refl _)) (Nat.le_of_lt hs))⟩

theorem read_edge (v : Source.Valid M b d) (hH : 2 ≤ H)
    (e : Edge s H S T) (hs : d.PO b < S 0)
    (test : Test (M.prod (L.prod L)) r G) (hr : r ≤ H)
    (hx : L.ok (S 0) x) (hy : L.ok (S 0) y) (p : Read M L b N G d x y S) :
    Read M L b N G d (L.push 0 (T 0) x) (L.push 0 (T 0) y) T := by
  obtain ⟨q,hq,w,le⟩ := transportRow (r := 1) v hH e hs
  have tv := Nat.le_of_lt (e.before (Nat.zero_le _) (Nat.zero_le _))
  have t := e.dst.lt (Nat.zero_le _)
  have f := sourceFront v hH e.src hs
  have sm := Nat.lt_of_le_of_lt le (e.dst.lt hH)
  have a := read_move test hr v f hx hy hq sm p
  have eq := w.agree 0 (Nat.zero_le _)
  rw [eq,L.fixed hx hq w.fix (Nat.le_of_eq eq) t,
    L.fixed hy hq w.fix (Nat.le_of_eq eq) t] at a
  apply (read_fixed v hq (Nat.le_of_lt (f.lt (Nat.zero_le _))) w.fix hs
    (L.extOk hx f.base tv t)).mp
  exact read_raise (fun i hi => w.agree i (by omega)) le a

theorem refuse_edge (v : Source.Valid M b d) (hH : 3 ≤ H)
    (e : Edge s H S T) (hs : d.PO b < S 0)
    (hx : L.ok (S 0) x) (hy : L.ok (S 0) y) (p : Refuse M L b N G d x y S) :
    Refuse M L b N G d (L.push 0 (T 0) x) (L.push 0 (T 0) y) T := by
  obtain ⟨q,hq,w,le⟩ := transportRow (r := 2) v hH e hs
  have tv := Nat.le_of_lt (e.before (Nat.zero_le _) (Nat.zero_le _))
  have t := e.dst.lt (Nat.zero_le _)
  have f := sourceFront v hH e.src hs
  have sm := Nat.lt_of_le_of_lt le (e.dst.lt hH)
  have a := refuse_move v f hs hx hy hq sm p
  have eq := w.agree 0 (Nat.zero_le _)
  rw [eq,L.fixed hx hq w.fix (Nat.le_of_eq eq) t,
    L.fixed hy hq w.fix (Nat.le_of_eq eq) t] at a
  have ht := Nat.lt_of_lt_of_le hs tv
  apply (refuse_fixed v (sourceFront v hH e.dst ht) ht (L.extOk hx f.base tv t) hq
    (Nat.le_of_lt (f.lt (Nat.zero_le _))) w.fix hs).mp
  exact refuse_raise (fun i hi => w.agree i (by omega)) le a

end LTF.E
