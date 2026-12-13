import LTF.E.Storage
import LTF.E.ReadEdge

/-! Concrete finite commands used in the two qualification bits.
The fresh pair belongs to the new time. A change to the old source
never changes that pair in the comparisons below. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H b N r j k u : Nat} {B T U : Col} {D X : Type}
  {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
  {G J : D × X × X → Col → Prop} {low : X → Col → Prop}
  {range : Source D → X → X → Prop} {d : Source D} {x y : X}

/-- The range of the two input cells depends only on data fixed below the
cut. This condition says nothing about either reading or any command. -/
def RangeBack (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b : Nat)
    (range : Source D → X → X → Prop) : Prop :=
  ∀ {d j t x y}, Source.Valid M b d → Row s (B H+1) j → Fix s j d.c →
    act s j (d.PO b) < t → t < s → L.ok t x → L.ok t y →
      (range (d.shift M j) x y ↔ range d x y)

def DenyTwo (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (r : Nat)
    (low : X → Col → Prop) (range : Source D → X → X → Prop)
    (R S : Source D → X → X → Col → Prop) (d : Source D) (T : Col) : Prop :=
  ∀ j, Row s (B H+1) j → act s j (T r) < s →
    ∀ x y, L.ok (act s j (T 0)) x → L.ok (act s j (T 0)) y →
    low x (image s j T) → low y (image s j T) → range (d.shift M j) x y →
    R (d.shift M j) x y (image s j T) → S (d.shift M j) x y (image s j T) → False

def L0 (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b N : Nat)
    (low : X → Col → Prop) (range : Source D → X → X → Prop)
    (G J : D × X × X → Col → Prop) : Source D → Col → Prop :=
  DenyTwo M L 3 low range (Read M L b N G) (Read M L b N J)

def D1 (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b N : Nat)
    (low : X → Col → Prop) (range : Source D → X → X → Prop)
    (G J : D × X × X → Col → Prop) : Source D → Col → Prop :=
  Denies M 3 (L0 M L b N low range G J)

def D2 (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b N : Nat)
    (low : X → Col → Prop) (range : Source D → X → X → Prop)
    (G J : D × X × X → Col → Prop) : Source D → Col → Prop :=
  DenyTwo M L 4 low range (Refuse M L b N G) (Refuse M L b N J)

theorem Front.change (f : Front s (B H+1) r T) (e : ∀ i, i ≤ r → T i = U i) :
    Front s (B H+1) r U := by
  constructor
  · constructor
    · rw [← e _ (Nat.le_refl _)]; exact f.top
    · intro i j hi hj
      rw [← e i (by omega), ← e j hj]
      exact f.strict i j hi hj
  · rw [← e _ (Nat.zero_le _)]; exact f.start

private theorem topBelow (f : Front s (B H+1) r T)
    {t : Nat} (ht : t < T 0) (hk : act s k (T r) < s) :
    act s k t < s :=
  Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt ht)) ((f.map hk).lt (Nat.zero_le _))

/-- After a further action k, an earlier change j to the source can be
tested by the lifted row at exactly the same inputs. -/
private theorem slide (src : Source.Valid M b d) (f : Front s (B H+1) r T)
    (hj : Row s (B H+1) j) (hk : Row s (B H+1) k)
    (gap : act s j (d.PO b) < T 0) (hs : act s k (T r) < s) :
    Source.Valid M b (d.shift M k) ∧
    ((d.shift M j).shift M k) = (d.shift M k).shift M (table s k j) ∧
    act s (table s k j) ((d.shift M k).PO b) < image s k T 0 := by
  have t := topBelow f gap hs
  have t₀ := Nat.lt_of_le_of_lt (act_mono (act_ge (Nat.le_of_lt src.right.top) j)) t
  have t₁ : act s (table s k j) (act s k (d.PO b)) < s := by
    rw [act_intertwine]; exact t
  refine ⟨src.map hk t₀, ?_, ?_⟩
  · rw [src.compose hj hk t, src.compose hk (hk.lift hj src.left.base) t₁,
      comp_intertwine]
  · simp only [Source.shift, image, act_intertwine]
    exact act_strict t gap

variable {R S : Source D → X → X → Col → Prop}

theorem DenyTwo.move (src : Source.Valid M b d) (f : Front s (B H+1) r T)
    (gap : d.PO b < T 0) (hj : Row s (B H+1) j)
    (p : DenyTwo M L r low range R S d T) :
    DenyTwo M L r low range R S (d.shift M j) (image s j T) := by
  intro k hk hs
  have top := topBelow f gap (show act s (comp s k j) (T r) < s by
    rw [act_comp]; exact hs)
  rw [act_comp] at top
  rw [src.compose hj hk top, ← image_comp]
  have q := p _ (hk.comp hj) (by rw [act_comp]; exact hs)
  rw [act_comp] at q
  exact q

private theorem readSame (e : ∀ i, i ≤ 2 → T i = U i)
    (p : Read M L b N G d x y T) : Read M L b N G d x y U :=
  read_raise (fun i hi => e i (by omega)) (Nat.le_of_eq (e _ (Nat.le_refl _))) p

private theorem refuseSame (e : ∀ i, i ≤ 3 → T i = U i)
    (p : Refuse M L b N G d x y T) : Refuse M L b N G d x y U :=
  refuse_raise (fun i hi => e _ (by omega)) (Nat.le_of_eq (e _ (Nat.le_refl _))) p

theorem DenyTwo.congr (lo : Test L 1 low) (hr : 1 ≤ r)
    (p₁ : ∀ {T U d x y}, (∀ i, i ≤ r → T i = U i) → R d x y T → R d x y U)
    (p₂ : ∀ {T U d x y}, (∀ i, i ≤ r → T i = U i) → S d x y T → S d x y U)
    (f : Front s (B H+1) r T) (e : ∀ i, i ≤ r → T i = U i)
    (p : DenyTwo M L r low range R S d T) :
    DenyTwo M L r low range R S d U := by
  intro j hj hs x y hx hy lx ly ran pR pS
  have js : act s j (T r) < s := by rw [e r (Nat.le_refl _)]; exact hs
  have a := ((f.change e).map hs).cut hr
  have c := (f.map js).cut hr
  have eq (i : Nat) (hi : i ≤ r) : image s j U i = image s j T i := by
    unfold image; rw [e _ hi]
  have t := p j hj js x y
  rw [e 0 (Nat.zero_le _)] at t
  exact t hx hy (lo.congr a c hx (fun i hi => eq i (by omega)) lx)
    (lo.congr a c hy (fun i hi => eq i (by omega)) ly)
    ran (p₁ eq pR) (p₂ eq pS)


private theorem cutFix (src : Source.Valid M b d) (hf : Fix s j d.c) (k : Nat) :
    Fix s (table s k j) (d.shift M k).c :=
  fix_lift (Nat.le_of_lt (Nat.lt_trans src.cut (src.left.lt (Nat.zero_le _)))) hf k

theorem L0_shift (rb : RangeBack M L b range)
    (src : Source.Valid M b d) (f : Front s (B H+1) 3 T)
    (gap : act s j (d.PO b) < T 0) (hj : Row s (B H+1) j) (hf : Fix s j d.c)
    (p : L0 M L b N low range G J d T) :
    L0 M L b N low range G J (d.shift M j) T := by
  intro k hk hs x y hx hy lx ly ran m n
  obtain ⟨src',eq,lt⟩ := slide src f hj hk gap hs
  rw [eq] at ran m n
  have h := hk.lift hj f.base
  have l := cutFix src hf k
  exact p k hk hs x y hx hy lx ly
    ((rb src' h l lt ((f.map hs).lt (Nat.zero_le _)) hx hy).mp ran)
    (read_back src' h l m) (read_back src' h l n)

theorem refuse_shift (src : Source.Valid M b d) (f : Front s (B H+1) 3 T)
    (gap : act s j (d.PO b) < T 0) (hj : Row s (B H+1) j) (hf : Fix s j d.c)
    (p : Refuse M L b N G d x y T) : Refuse M L b N G (d.shift M j) x y T := by
  intro k hk hs q
  obtain ⟨src',eq,_⟩ := slide src f hj hk gap hs
  rw [eq] at q
  exact p k hk hs (read_back src' (hk.lift hj f.base) (cutFix src hf _) q)

theorem D2_back (rb : RangeBack M L b range)
    (src : Source.Valid M b d) (f : Front s (B H+1) 4 T)
    (gap : act s j (d.PO b) < T 0) (hj : Row s (B H+1) j) (hf : Fix s j d.c)
    (p : D2 M L b N low range G J (d.shift M j) T) :
    D2 M L b N low range G J d T := by
  intro k hk hs x y hx hy lx ly ran m n
  obtain ⟨src',eq,lt⟩ := slide src f hj hk gap hs
  have q := p k hk hs x y hx hy lx ly
  rw [eq] at q
  have h := hk.lift hj f.base
  have l := cutFix src hf k
  have fr := (f.map hs).cut (by decide : 3 ≤ 4)
  exact q ((rb src' h l lt (fr.lt (Nat.zero_le _)) hx hy).mpr ran)
    (refuse_shift src' fr lt h l m) (refuse_shift src' fr lt h l n)

theorem D1_back (rb : RangeBack M L b range)
    (src : Source.Valid M b d) (f : Front s (B H+1) 4 T)
    (gap : act s j (d.PO b) < T 0) (hj : Row s (B H+1) j) (hf : Fix s j d.c)
    (p : D1 M L b N low range G J (d.shift M j) T) :
    D1 M L b N low range G J d T := by
  intro k hk hs q
  obtain ⟨src',eq,lt⟩ := slide src f hj hk gap hs
  apply p k hk hs
  rw [eq]
  exact L0_shift rb src' ((f.map hs).cut (by decide)) lt
    (hk.lift hj f.base) (cutFix src hf k) q

private def Unseen (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b r : Nat)
    (R : Source D → X → X → Col → Prop) : Prop :=
  ∀ {d T j u x y}, Source.Valid M b d → Front s (B H+1) r T → d.PO b < T 0 →
    d.PO b < u → u ≤ s → Row s (B H+1) j → Fix s j u →
    L.ok (T 0) x → L.ok (T 0) y → (R (d.shift M j) x y T ↔ R d x y T)

private theorem unseenRead : Unseen M L b 3 (Read M L b N G) :=
  fun src _ _ hm hu hj hf hx _ => read_fixed src hj hu hf hm hx

private theorem unseenRefuse : Unseen M L b 4 (Refuse M L b N G) :=
  fun src f gap hm hu hj hf hx _ =>
    refuse_fixed src (f.cut (by decide)) gap hx hj hu hf hm

private theorem denyInvisible (a : Unseen M L b r R) (c : Unseen M L b r S)
    (rb : RangeBack M L b range) (src : Source.Valid M b d)
    (f : Front s (B H+1) r T) (gap : d.PO b < T 0)
    (hm : d.PO b < u) (hu : u ≤ s) (hj : Row s (B H+1) j) (hf : Fix s j u) :
    DenyTwo M L r low range R S d T ↔ DenyTwo M L r low range R S (d.shift M j) T := by
  have g : act s j (d.PO b) < T 0 := by rw [hf _ hm]; exact gap
  have both {k : Nat} (hk : Row s (B H+1) k) (hs : act s k (T r) < s)
      {x y : X} (hx : L.ok (act s k (T 0)) x) (hy : L.ok (act s k (T 0)) y) :
      (range ((d.shift M j).shift M k) x y ↔ range (d.shift M k) x y) ∧
      (R ((d.shift M j).shift M k) x y (image s k T) ↔ R (d.shift M k) x y (image s k T)) ∧
      (S ((d.shift M j).shift M k) x y (image s k T) ↔ S (d.shift M k) x y (image s k T)) := by
    obtain ⟨src',eq,lt⟩ := slide src f hj hk g hs
    rw [eq]
    have h := hk.lift hj f.base
    have fr := f.map hs
    have cut := cutFix src (fun i hi => hf i
      (Nat.lt_trans hi (Nat.lt_trans src.cut (Nat.lt_trans src.before hm)))) k
    have t := topBelow f gap hs
    have t₁ := act_strict t gap
    have t₂ := act_strict t hm
    have hl := fix_lift hu hf k
    exact ⟨rb src' h cut lt (fr.lt (Nat.zero_le _)) hx hy,
           a src' fr t₁ t₂ (act_le _ _ _) h hl hx hy,
           c src' fr t₁ t₂ (act_le _ _ _) h hl hx hy⟩
  constructor
  · intro p k hk hs x y hx hy lx ly ran m n
    obtain ⟨eq₁,eq₂,eq₃⟩ := both hk hs hx hy
    exact p k hk hs x y hx hy lx ly (eq₁.mp ran) (eq₂.mp m) (eq₃.mp n)
  · intro p k hk hs x y hx hy lx ly ran m n
    obtain ⟨eq₁,eq₂,eq₃⟩ := both hk hs hx hy
    exact p k hk hs x y hx hy lx ly (eq₁.mpr ran) (eq₂.mpr m) (eq₃.mpr n)


theorem L0_move : CanMove M b 3 (L0 M L b N low range G J) :=
  fun src f gap hj _ p => DenyTwo.move src f gap hj p

theorem L0_congr (lo : Test L 1 low)
    (f : Front s (B H+1) 3 T) (e : ∀ i, i ≤ 3 → T i = U i)
    (p : L0 M L b N low range G J d T) :
    L0 M L b N low range G J d U :=
  DenyTwo.congr (R := Read M L b N G) (S := Read M L b N J) lo (by decide)
    (fun z => readSame (fun i hi => z i (by omega)))
    (fun z => readSame (fun i hi => z i (by omega))) f e p

theorem D1_test (lo : Test L 1 low) (rb : RangeBack M L b range) :
    StorageTest M b (D1 M L b N low range G J) := by
  constructor
  · intro d T U _ f _ e p j hj hs q
    apply p j hj (by rw [e 4 (by decide)]; exact hs)
    exact L0_congr lo (((f.change e).map hs).cut (by decide))
      (fun i hi => by unfold image; rw [e i (by omega)]) q
  · exact Denies.move (Y := L0 M L b N low range G J)
  · exact D1_back rb
  · intro d T j u src f gap hm hu hj hf
    have g : act s j (d.PO b) < T 0 := by rw [hf _ hm]; exact gap
    have eq {k : Nat} (hk : Row s (B H+1) k) (hs : act s k (T 4) < s) :
        L0 M L b N low range G J (d.shift M k) (image s k T) ↔
        L0 M L b N low range G J ((d.shift M j).shift M k) (image s k T) := by
      obtain ⟨src',e,_⟩ := slide src f hj hk g hs
      rw [e]
      have t := topBelow f gap hs
      exact denyInvisible unseenRead unseenRead rb src' ((f.map hs).cut (by decide))
        (act_strict t gap) (act_strict t hm) (act_le _ _ _)
        (hk.lift hj f.base) (fix_lift hu hf k)
    exact ⟨fun p k hk hs q => p k hk hs ((eq hk hs).mpr q),
           fun p k hk hs q => p k hk hs ((eq hk hs).mp q)⟩

theorem D2_test (lo : Test L 1 low) (rb : RangeBack M L b range) :
    StorageTest M b (D2 M L b N low range G J) := by
  constructor
  · intro d T U _ f _ e p
    exact DenyTwo.congr (R := Refuse M L b N G) (S := Refuse M L b N J) lo (by decide)
      (fun z => refuseSame (fun i hi => z i (by omega)))
      (fun z => refuseSame (fun i hi => z i (by omega))) f e p
  · exact fun src f gap hj _ p => DenyTwo.move src f gap hj p
  · exact D2_back rb
  · exact denyInvisible unseenRefuse unseenRefuse rb


end LTF.E
