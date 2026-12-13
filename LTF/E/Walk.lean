import LTF.E.Geometry
import LTF.E.Rows
import LTF.E.Tests

/-! Comparing a read made at a later time with the original action on an
input.  Each intermediate argument is checked at rank one. -/

namespace LTF.E
open Laver Laver.Columns

variable {s h H b N : Nat} {X : Type} {D : Slots s h X}
  {low : X → Col → Prop} {pre : Nat → X → X → Prop} {cut : X → Nat}
  {Z T U O PO A C : Col} {x y : X}

def Ready (D : Slots s h X) (low : X → Col → Prop) (Z : Col) (p : X × X) : Prop :=
  (D.prod D).ok (Z 0) p ∧ low p.1 Z ∧ low p.2 Z

def Adj (pre : Nat → X → X → Prop) (t : Nat) (p q : X × X) : Prop :=
  (pre t p.1 q.1 ∧ pre t p.2 q.2) ∨ (pre t q.1 p.1 ∧ pre t q.2 p.2)

inductive Walk (D : Slots s h X) (low : X → Col → Prop)
    (pre : Nat → X → X → Prop) (Z : Col) : Nat → X × X → X × X → Prop
  | nil {p} : Ready D low Z p → Walk D low pre Z 0 p p
  | cons {p q r n} : Ready D low Z p → Adj pre (Z 0) p q →
      Walk D low pre Z n q r → Walk D low pre Z (n+1) p r

theorem Walk.first {p q n} (w : Walk D low pre Z n p q) : Ready D low Z p := by
  cases w with
  | nil hp => exact hp
  | cons hp _ _ => exact hp

theorem Walk.last {p q n} (w : Walk D low pre Z n p q) : Ready D low Z q := by
  induction w with
  | nil hp => exact hp
  | cons _ _ _ ih => exact ih

private def Seen (D : Slots s h X) (low : X → Col → Prop) (Z : Col) (x : X) : Prop :=
  D.ok (Z 0) x ∧ low x Z

private theorem Seen.both (hx : Seen D low Z x) (hy : Seen D low Z y) :
    Ready D low Z (x,y) :=
  ⟨⟨hx.1,hy.1⟩,hx.2,hy.2⟩

private theorem zigzag {a b c d e f g i j k : X}
    (refl : ∀ {t x}, D.ok t x → pre t x x)
    (ha : Seen D low Z a) (hb : Seen D low Z b) (hc : Seen D low Z c)
    (hd : Seen D low Z d) (he : Seen D low Z e) (hf : Seen D low Z f)
    (hg : Seen D low Z g) (hi : Seen D low Z i) (hj : Seen D low Z j) (hk : Seen D low Z k)
    (ab : pre (Z 0) a b) (cb : pre (Z 0) c b) (cd : pre (Z 0) c d)
    (ed : pre (Z 0) e d) (ef : pre (Z 0) e f) (gf : pre (Z 0) g f)
    (ij : pre (Z 0) i j) (kj : pre (Z 0) k j) : Walk D low pre Z 8 (a,i) (g,k) :=
  .cons (q := (b,i)) (ha.both hi) (.inl ⟨ab,refl hi.1⟩) <|
  .cons (q := (c,i)) (hb.both hi) (.inr ⟨cb,refl hi.1⟩) <|
  .cons (q := (d,i)) (hc.both hi) (.inl ⟨cd,refl hi.1⟩) <|
  .cons (q := (e,i)) (hd.both hi) (.inr ⟨ed,refl hi.1⟩) <|
  .cons (q := (f,i)) (he.both hi) (.inl ⟨ef,refl hi.1⟩) <|
  .cons (q := (g,i)) (hf.both hi) (.inr ⟨gf,refl hi.1⟩) <|
  .cons (q := (g,j)) (hg.both hi) (.inl ⟨refl hg.1,ij⟩) <|
  .cons (q := (g,k)) (hg.both hj) (.inr ⟨refl hg.1,kj⟩) <|
  .nil (hg.both hk)

private theorem Seen.map {j : Nat} (hx : Seen D low T x) (test : Test D 1 low)
    (ht : Front s h 1 T) (hz : Front s h 1 Z)
    (hj : Row s h j) (he : ∀ i, i ≤ 1 → act s j (T i) = Z i) :
    Seen D low Z (D.push j (Z 0) x) := by
  have hs := Nat.lt_of_le_of_lt (Nat.le_of_eq (he 1 (by decide))) hz.top
  have hv := D.valid hx.1 hj (Nat.le_of_eq (he 0 (by decide))) (hz.lt (Nat.zero_le _))
  have hl := test.move ht hx.1 hj hs hx.2
  rw [he 0 (by decide)] at hl
  have e : image s j T 0 = Z 0 := he 0 (by decide)
  exact ⟨hv,test.congr (ht.map hs) hz (x := D.push j (Z 0) x) (by rw [e]; exact hv) he hl⟩

private theorem Seen.extend {j : Nat} {t : Nat}
    (hx : Seen D low T (D.push j (T 0) x)) (test : Test D 1 low)
    (hY : D.ok t x) (ht : h ≤ T 0) (hj : Row s h j) (he : act s j t ≤ T 0)
    (e : Edge s 1 T Z) : Seen D low Z (D.push j (Z 0) x) := by
  have ht₀ := e.src.lt (Nat.zero_le _)
  have hz₀ := e.dst.lt (Nat.zero_le _)
  have htz := Nat.le_of_lt (e.before (Nat.zero_le _) (Nat.zero_le _))
  have hl := test.edge (Nat.le_refl _) e ht hx.1 hx.2
  rw [D.extend hY (Nat.le_trans ht (Nat.le_of_lt ht₀)) hj he ht₀ htz hz₀] at hl
  exact ⟨D.valid hY hj (Nat.le_trans he htz) hz₀,hl⟩

private theorem compareThen {j k t v w : Nat} (ord : SlotOrder D cut pre)
    (hx : D.ok t x) (ht : t ≤ s) (hh : h ≤ s)
    (hj : Row s h j) (hk : Row s h k) (fix : Fix s j (cut x + 1))
    (h₁ : act s j t ≤ v) (hv : v < s) (h₂ : act s k v ≤ w) (hw : w < s) :
    pre w (D.push (comp s k j) w x) (D.push k w x) := by
  have tv := Nat.le_trans (act_ge ht j) h₁
  have hpre := ord.mono (D.valid hx hj h₁ hv) (D.extOk hx hh tv hv)
    (ord.back hx hj fix h₁ hv) hk h₂ hw
  rwa [D.mul hx hj h₁ hv hk h₂ hw, D.afterExt hx hh tv hv hk h₂ hw] at hpre

private theorem compareAfter {j k t v w : Nat} (ord : SlotOrder D cut pre)
    (hx : D.ok t x) (hh : h ≤ s)
    (hj : Row s h j) (hk : Row s h k) (fix : Fix s k (act s j (cut x) + 1))
    (h₁ : act s j t ≤ v) (hv : v < s) (h₂ : act s k v ≤ w) (hw : w < s) :
    pre w (D.push (comp s k j) w x) (D.push j w x) := by
  have hfix : Fix s k (cut (D.push j v x) + 1) := by rw [ord.cutMove hx hj h₁ hv]; exact fix
  have hpre := ord.back (D.valid hx hj h₁ hv) hk hfix h₂ hw
  rwa [D.mul hx hj h₁ hv hk h₂ hw,
    D.extend hx hh hj h₁ hv (Nat.le_trans (act_ge (Nat.le_of_lt hv) k) h₂) hw] at hpre

private theorem Seen.join {i j t : Nat} {Y : Col}
    (hx : Seen D low Y (D.push j (Y 0) x)) (test : Test D 1 low)
    (hy : Front s h 1 Y) (ht : Front s h 1 T) (hz : Edge s 1 T Z)
    (hX : D.ok t x) (hj : Row s h j) (hj' : act s j t ≤ Y 0)
    (hi : Row s h i) (he : ∀ k, k ≤ 1 → act s i (Y k) = T k) :
    Seen D low Z (D.push (comp s i j) (Z 0) x) := by
  have hi' := Nat.le_of_eq (he 0 (by decide))
  have a := hx.map test hy ht hi he
  have b := a.extend test hx.1 ht.start hi hi' hz
  rwa [D.mul hX hj hj' (hy.lt (Nat.zero_le _)) hi (Nat.le_trans hi'
    (Nat.le_of_lt (hz.before (Nat.zero_le _) (Nat.zero_le _)))) (hz.dst.lt (Nat.zero_le _))] at b

private theorem fixCut {i c d : Nat} (hf : Fix s i c) (hd : d ≤ c) : Fix s i d :=
  fun a ha => hf a (Nat.lt_of_lt_of_le ha hd)

/-- The first input x is selected at U; the second may already be given at T.
The image of x is computed before extending x to T. -/
theorem Reverse.walk {S : Nat → Col} {P W c Q : Nat}
    (w : Reverse s H b N O PO U T A C S P W c Q)
    (hb : 1 ≤ b) (hH : b < H) (fo : Front s h 1 O) (hc : c < O 0)
    (step : Edge s H U T) (hp : Row s h P) (hw : Row s h W) (sync : act s P (U 0) = T 0)
    (ord : SlotOrder D cut pre) (refl : ∀ {t a}, D.ok t a → pre t a a)
    (test : Test D 1 low) (hx : D.ok (U 0) x) (hy : D.ok (T 0) y)
    (cx : cut x < c) (cy : cut y < c) (cx' : cut (D.push P (T 0) x) < c)
    (lx : low (D.push 0 (T 0) x) T) (ly : low y T) (lx' : low (D.push P (T 0) x) T) :
    let Z := image s Q (S 0)
    Walk D low pre Z 8
      (D.push (comp s Q (table s W P)) (Z 0) (D.push 0 (T 0) x), D.push Q (Z 0) y)
      (D.push (table s Q W) (Z 0) (D.push P (T 0) x), D.push (table s Q W) (Z 0) y) := by
  let I := table s Q W
  let J := table s Q P
  let L := table s Q Q
  let M := table s Q (table s W P)
  let A' := image s Q A
  let C' := image s Q C
  let P' := image s Q PO
  let Z := image s Q (S 0)
  let u := D.push 0 (T 0) x
  let v := D.push P (T 0) x
  have hh := fo.base
  have hq : Row s h Q := ⟨w.first.small,fixCut w.first.fix fo.start⟩
  have hi : Row s h I := hq.lift hw hh
  have hj : Row s h J := hq.lift hp hh
  have hl : Row s h L := hq.lift hq hh
  have hm : Row s h M := hq.lift (hw.lift hp hh) hh
  have h₀ := Nat.zero_le 1
  have hb₀ := Nat.zero_le b
  have ut := Nat.le_of_lt (step.before (Nat.zero_le _) (Nat.zero_le _))
  have fT : Front s h 1 T := ⟨step.dst.cut (Nat.le_trans hb (Nat.le_of_lt hH)),
    Nat.le_trans fo.start (Nat.le_trans (act_ge (Nat.le_of_lt (fo.lt h₀)) Q)
      (Nat.le_of_eq (w.first.agree 0 hb₀)))⟩
  have t := fT.lt h₀
  have ub := step.src.lt (Nat.zero_le _)
  have ij : ∀ i, i ≤ 1 → act s I (T i) = A' i :=
    fun i h => w.iHead i (Nat.le_trans h hb)
  have jj : ∀ i, i ≤ 1 → act s J (T i) = P' i :=
    fun i h => w.jHead i (Nat.le_trans h hb)
  have mj : ∀ i, i ≤ 1 → act s M (A' i) = C' i :=
    fun i h => w.mHead i (Nat.le_trans h hb)
  have q₀ : act s Q (T 0) ≤ A' 0 := Nat.le_of_eq (w.qLow 0 h₀)
  have i₀ := Nat.le_of_eq (ij 0 h₀)
  have j₀ := Nat.le_of_eq (jj 0 h₀)
  have m₀ := Nat.le_of_eq (mj 0 h₀)
  have ta := Nat.le_trans (act_ge (Nat.le_of_lt t) Q) q₀
  have fA : Front s h 1 A' := ⟨w.lowEdge.dst, Nat.le_trans fT.start ta⟩
  have fP : Front s h 1 P' := ⟨w.lowEdge.src,
    Nat.le_trans fT.start (Nat.le_trans (act_ge (Nat.le_of_lt t) J) j₀)⟩
  have cZ : Edge s 1 C' Z := w.skip.cut (Nat.le_trans hb (Nat.le_of_lt hH))
  have aZ : Edge s 1 A' Z := (w.old.trans w.skip).cut (Nat.le_trans hb (Nat.le_of_lt hH))
  have fC : Front s h 1 C' := ⟨cZ.src,
    Nat.le_trans fA.start (Nat.le_trans (act_ge (Nat.le_of_lt (fA.lt h₀)) M) m₀)⟩
  have z := cZ.dst.lt h₀
  have az := Nat.le_of_lt (aZ.before h₀ h₀)
  have cz := Nat.le_of_lt (cZ.before h₀ h₀)
  have qz := Nat.le_trans q₀ az
  have iz := Nat.le_trans i₀ az
  have mz := Nat.le_trans m₀ cz
  have hu : Seen D low T u := ⟨D.extOk hx hh ut t,lx⟩
  have hv : Seen D low T v := ⟨D.valid hx hp (Nat.le_of_eq sync) t,lx'⟩
  have hy' : Seen D low T y := ⟨hy,ly⟩
  have sq {a} (ha : Seen D low T a) : Seen D low A' (D.push Q (A' 0) a) :=
    ha.map test fT fA hq w.qLow
  have si {a} (ha : Seen D low T a) : Seen D low A' (D.push I (A' 0) a) :=
    ha.map test fT fA hi ij
  have se {a} (ha : Seen D low T a) : Seen D low A' (D.push 0 (A' 0) a) := by
    have e := ha.map test fT fA hl w.lLow
    rw [D.fixed (v := A' 0) ha.1 hl w.lFix (Nat.le_of_eq (w.lLow 0 h₀)) (fA.lt h₀)] at e
    exact e
  have zq {a} (ha : Seen D low T a) : Seen D low Z (D.push Q (Z 0) a) :=
    (sq ha).extend test ha.1 fA.start hq q₀ aZ
  have zi {a} (ha : Seen D low T a) : Seen D low Z (D.push I (Z 0) a) :=
    (si ha).extend test ha.1 fA.start hi i₀ aZ
  have ze {a} (ha : Seen D low T a) : Seen D low Z (D.push 0 (Z 0) a) :=
    (se ha).extend test ha.1 fA.start (Row.id hh)
      (by rw [act_zero (Nat.le_of_lt t)]; exact ta) aZ
  have a := (sq hu).join test fA fC cZ hu.1 hq q₀ hm mj
  have b' := (se hu).map test fA fC hm mj
  have b'' := b'.extend test (se hu).1 fC.start hm m₀ cZ
  rw [D.afterExt hu.1 hh ta (fA.lt h₀) hm mz z] at b''
  have d := (si hu).join test fA fC cZ hu.1 hi i₀ hm mj
  have e := (hu.map test fT fP hj jj).extend test hu.1 fP.start hj j₀ w.lowEdge
  have e' := e.extend test hu.1 fA.start hj
    (Nat.le_trans j₀ (Nat.le_of_lt (w.lowEdge.before h₀ h₀))) aZ
  have hcx : cut u < c := by
    unfold u
    rw [ord.cutMove hx (Row.id hh) (show act s 0 (U 0) ≤ T 0 by
      rw [act_zero (Nat.le_of_lt ub)]; exact ut) t, act_zero
        (Nat.le_trans (Nat.le_of_lt cx) (Nat.le_of_lt (Nat.lt_trans hc (fo.lt h₀))))]
    exact cx
  have qfix : Fix s Q c := fixCut w.first.fix (Nat.le_of_lt hc)
  have cq := compareThen ord hu.1 (Nat.le_of_lt t) hh hq hm (fixCut qfix hcx)
    q₀ (fA.lt h₀) mz z
  have ci := compareThen ord hu.1 (Nat.le_of_lt t) hh hi hm (fixCut w.iFix hcx)
    i₀ (fA.lt h₀) mz z
  have cj : act s J (cut u) < c := by
    have hp' : act s P (cut x) < c := by
      rwa [ord.cutMove hx hp (Nat.le_of_eq sync) t] at cx'
    have ux : cut u = cut x := by
      unfold u
      rw [ord.cutMove hx (Row.id hh) (show act s 0 (U 0) ≤ T 0 by
        rw [act_zero (Nat.le_of_lt ub)]; exact ut) t,
        act_zero (Nat.le_trans (Nat.le_of_lt cx) (Nat.le_of_lt (Nat.lt_trans hc (fo.lt h₀))))]
    have hq1 := w.first.fix (cut x) (Nat.lt_trans cx hc)
    have hq2 := w.first.fix (act s P (cut x)) (Nat.lt_trans hp' hc)
    calc
      _ = act s J (act s Q (cut x)) := by rw [hq1,ux]
      _ = act s Q (act s P (cut x)) := act_intertwine _ _ _ _
      _ < c := by rw [hq2]; exact hp'
  have ij₀ : act s I (P' 0) ≤ Z 0 := by
    have eq : act s I (act s J (T 0)) = C' 0 := w.ijHead 0 hb₀
    rw [jj 0 h₀] at eq
    exact Nat.le_trans (Nat.le_of_eq eq) cz
  have cij := compareAfter ord hu.1 hh hj hi (fixCut w.iFix cj) j₀ (fP.lt h₀) ij₀ z
  have qu := Nat.lt_of_le_of_lt (act_mono ut) (Nat.lt_of_le_of_lt q₀ (fA.lt h₀))
  have jqu : act s J (act s Q (U 0)) ≤ Z 0 :=
    Nat.le_trans (Nat.le_of_eq w.current) az
  have qj := compareThen ord hx (Nat.le_of_lt ub) hh hq hj (fixCut qfix cx)
    (Nat.le_refl _) qu jqu z
  have jq : pre (Z 0) (D.push Q (Z 0) v) (D.push J (Z 0) u) := by
    unfold v u
    rw [D.mul hx hp (Nat.le_of_eq sync) t hq qz z,
      D.afterExt hx hh ut t hj (Nat.le_trans (act_mono (Nat.le_of_lt w.start)) jqu) z]
    unfold J at qj
    rw [comp_intertwine] at qj
    exact qj
  have im : comp s M I = comp s I J := w.split
  rw [← im] at cij
  have mq : comp s M Q = comp s Q (table s W P) := comp_intertwine _ _ _
  rw [mq] at a cq
  exact zigzag refl a b'' d e' (zq hv) (ze hv) (zi hv) (zq hy') (ze hy') (zi hy')
    cq ci cij jq (ord.back hv.1 hq (fixCut qfix cx') qz z)
    (ord.back hv.1 hi (fixCut w.iFix cx') iz z) (ord.back hy hq (fixCut qfix cy) qz z)
    (ord.back hy hi (fixCut w.iFix cy) iz z)


/-- A synchronized edge supplies the three low qualifications in the walk.
Both arguments can be introduced at U without any earlier representatives. -/
theorem Reverse.walkAt {S : Nat → Col} {P W c Q : Nat}
    (w : Reverse s H b N O PO U T A C S P W c Q)
    (hb : 1 ≤ b) (hH : b < H) (fo : Front s h 1 O) (hc : c < O 0)
    (step : Edge s H U T) (start : h ≤ U 0) (hp : Row s h P) (hw : Row s h W)
    (sync : ∀ i, i ≤ 1 → act s P (U i) = T i)
    (ord : SlotOrder D cut pre) (refl : ∀ {t a}, D.ok t a → pre t a a)
    (test : Test D 1 low) (hx : D.ok (U 0) x) (hy : D.ok (U 0) y)
    (cx : cut x < c) (cy : cut y < c) (cx' : act s P (cut x) < c)
    (lx : low x U) (ly : low y U) :
    let Z := image s Q (S 0)
    Walk D low pre Z 8
      (D.push (comp s Q (table s W P)) (Z 0) (D.push 0 (T 0) x), D.push Q (Z 0) y)
      (D.push (table s Q W) (Z 0) (D.push P (T 0) x), D.push (table s Q W) (Z 0) y) := by
  have hr := Nat.le_trans hb (Nat.le_of_lt hH)
  have ut := Nat.le_of_lt (step.before (Nat.zero_le _) (Nat.zero_le _))
  have fU : Front s h 1 U := ⟨step.src.cut hr,start⟩
  have fT : Front s h 1 T := ⟨step.dst.cut hr,Nat.le_trans start ut⟩
  have hT := fT.lt (Nat.zero_le _)
  have hU := fU.lt (Nat.zero_le _)
  have hC : c ≤ s := Nat.le_of_lt (Nat.lt_trans hc (fo.lt (Nat.zero_le _)))
  have h₀ := sync 0 (Nat.zero_le _)
  have hcy : cut (D.push 0 (T 0) y) < c := by
    rw [ord.cutMove hy (Row.id fo.base)
      (show act s 0 (U 0) ≤ T 0 by rw [act_zero (Nat.le_of_lt hU)]; exact ut) hT,
      act_zero (Nat.le_trans (Nat.le_of_lt cy) hC)]
    exact cy
  have hcx : cut (D.push P (T 0) x) < c := by
    rw [ord.cutMove hx hp (Nat.le_of_eq h₀) hT]; exact cx'
  have ax : Seen D low U x := ⟨hx,lx⟩
  have a := w.walk hb hH fo hc step hp hw h₀ ord refl test hx (D.extOk hy fo.base ut hT)
    cx hcy hcx (test.edge hr step start hx lx) (test.edge hr step start hy ly)
    (ax.map test fU fT hp sync).2
  have hq : Row s h Q := ⟨w.first.small,fixCut w.first.fix fo.start⟩
  have az := (w.old.trans w.skip).before (Nat.zero_le _) (Nat.zero_le _)
  have qz := Nat.le_trans (Nat.le_of_eq (w.qLow 0 (Nat.zero_le _))) (Nat.le_of_lt az)
  have iz := Nat.le_trans (Nat.le_of_eq (w.iHead 0 (Nat.zero_le _))) (Nat.le_of_lt az)
  have z := w.skip.dst.lt (Nat.zero_le _)
  dsimp only at a ⊢
  rwa [D.afterExt hy fo.base ut hT hq qz z,
       D.afterExt hy fo.base ut hT (hq.lift hw fo.base) iz z] at a

end LTF.E
