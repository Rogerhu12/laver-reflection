import LTF.B.FromTape.WalkBound

/-! Bidirectional conditional comparison at a common temporary.
The natural assumption used by the child comes from the conjunction
in the bounded test. The membership conjunct uses the outer value. -/
namespace LTF.B.FromTape.Witness.Walk.Bounded
open LTF.A.Model
open Source (equal member negS impS allS andS exS)
open Fresh (Shift)
open MatrixEnv (Bi)
open Pad (Both)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] [IsPA M] {C a b c d x y i j G H N t r w : M}

def connect : Bool → M → M → M
  | true => impS
  | false => andS

def quant : Bool → M → M → M
  | true => allS
  | false => exS

theorem body_eq (mode : Bool) (x G b : M) :
    body mode x G b = quant mode x (connect mode G b) := by cases mode <;> rfl

private theorem useProof {Γ : List M} (h : Implies a b) (p : Local Γ a) : Local Γ b :=
  .mp (.leaf (Syntax.imp h.1 h.2.1) h.2.2) p

private theorem projectLeft {Γ : List M} (p : Local Γ (andS a b)) : Local Γ a := by
  have ⟨wa,wn⟩ := children (Bottom.inner p.form)
  have z : Local (negS a :: Γ) (impS a (negS b)) :=
    Local.discharge wa (Local.explode wa wn (.weak _ (.hyp (Syntax.neg wa))) (.hyp wa))
  exact Local.indirect wa z (.weak _ p)

private theorem underImp (h : Under C c a) (k : Under C b d) :
    Under C (impS a b) (impS c d) := by
  have ⟨wc,wa⟩ := children h.2.1
  have ⟨wb,wd⟩ := children k.2.1
  have f := Syntax.imp wa wb
  have z : Local [c,impS a b,C] C := .weak _ (.weak _ (.hyp h.1))
  have u := Local.mp (useProof h z) (.hyp wc)
  have v := Local.mp (useProof k z) (.mp (.weak _ (.hyp f)) u)
  exact ⟨h.1,Syntax.imp f (Syntax.imp wc wd),
    (Local.discharge h.1 (Local.discharge f (Local.discharge wc v))).closed⟩

theorem combine (h : Bi C a b) (k : Bi C c d) : Bi C (andS a c) (andS b d) :=
  ⟨(underImp h.1 k.1.turn).turn,(underImp h.2 k.2.turn).turn⟩

private theorem guardedImp (back : Implies H G) (low : Implies G N)
    (h : Under (andS C N) a b) : Under C (impS G a) (impS H b) := by
  have wc := (children (Bottom.inner h.1)).1
  have ⟨wa,wb⟩ := children h.2.1
  have f := Syntax.imp low.1 wa
  have z : Local [H,impS G a,C] C := .weak _ (.weak _ (.hyp wc))
  have u : Local [H,impS G a,C] G := useProof back (.hyp back.1)
  have v := Local.mp (useProof h (z.combine (useProof low u))) (.mp (.weak _ (.hyp f)) u)
  exact ⟨wc,Syntax.imp f (Syntax.imp back.1 wb),
    (Local.discharge wc (Local.discharge f (Local.discharge back.1 v))).closed⟩

private theorem guardedAnd (go : Implies G H) (low : Implies G N)
    (h : Under (andS C N) a b) : Under C (andS G a) (andS H b) := by
  have wc := (children (Bottom.inner h.1)).1
  have z : Implies (andS C G) (andS C N) :=
    (Implies.imp (Implies.refl wc) low.neg).neg
  exact Under.guard go (z.trans h)

theorem innerLogic (mode : Bool) (h : Both i j) (wm : Formed c)
    (k : Bi (andS C i) a b) :
    Bi C (connect mode (andS i c) a) (connect mode (andS j c) b) := by
  have f := h.conj (Pad.same wm)
  have low : Implies (andS i c) i :=
    ⟨f.1.1,h.1.1,(Local.discharge f.1.1 (projectLeft (.hyp f.1.1))).closed⟩
  have other := f.2.trans low
  cases mode with
  | true => exact ⟨guardedImp f.2 low k.1,guardedImp f.1 other k.2⟩
  | false => exact ⟨guardedAnd f.1 low k.1,guardedAnd f.2 other k.2⟩

private theorem genOne (fc : lt C t) (fs : lt (allS x a) t) (ft : lt (allS y b) t)
    (p : Shift x t a r) (q : Shift y t b w) (h : Under C r w) :
    Under C (allS x a) (allS y b) := by
  have start := p.forward.specialize p.view.2.1 p.view.2.2.1
  have step := (h.trim start (Implies.refl q.view.2.2.1)).bind
    (Absence.high h.1 fc) (Absence.high start.1 fs)
  have ne : y ≠ t := Change.diff (lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) ft)
  have back := (q.backward.specialize q.view.2.2.1 q.view.2.1).bindAfter (q.free ne)
  exact step.trim (Implies.refl start.1) back

private theorem genBoth (fc : lt C t) (fs : lt (allS x a) t) (ft : lt (allS y b) t)
    (p : Shift x t a r) (q : Shift y t b w) (h : Bi C r w) :
    Bi C (allS x a) (allS y b) :=
  ⟨genOne fc fs ft p q h.1,genOne fc ft fs q p h.2⟩

private def cap (x a : M) := pair (allS x a) (allS x (negS a))

private theorem parts (h : lt (cap x a) t) :
    lt a t ∧ lt (negS a) t ∧ lt (allS x a) t ∧ lt (allS x (negS a)) t := by
  have l : lt (allS x a) t := lt_trans (fst_lt_pair _ _) h
  have r : lt (allS x (negS a)) t := lt_trans (snd_lt_pair _ _) h
  have small {b : M} (p : lt (allS x b) t) : lt b t :=
    lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) p
  exact ⟨small l,small r,l,r⟩

theorem bind (mode : Bool) (limit : M) (wa : Formed a) (wb : Formed b)
    (go : ∀ t r w, lt C t → lt (num 7) t → lt limit t →
      Shift x t a r → Shift y t b w → Bi C r w) :
    Bi C (quant mode x a) (quant mode y b) := by
  let t := pair (pair (cap x a) (cap y b)) (pair C (pair (num 7) limit))
  have fs : lt (cap x a) t := lt_trans (fst_lt_pair _ _) (fst_lt_pair _ _)
  have ft : lt (cap y b) t := lt_trans (snd_lt_pair _ _) (fst_lt_pair _ _)
  have fc : lt C t := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  have fh : lt (pair (num 7) limit) t := lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _)
  obtain ⟨sa,na,la,ka⟩ := parts fs
  obtain ⟨sb,nb,lb,kb⟩ := parts ft
  obtain ⟨r,p⟩ := Fresh.openAt x wa sa
  obtain ⟨w,q⟩ := Fresh.openAt y wb sb
  have h := go t r w fc (lt_trans (fst_lt_pair _ _) fh) (lt_trans (snd_lt_pair _ _) fh) p q
  cases mode with
  | true => exact genBoth fc la lb p q h
  | false =>
    have k := genBoth fc ka kb (p.neg na) (q.neg nb) ⟨h.2.turn,h.1.turn⟩
    exact ⟨k.2.turn,k.1.turn⟩

#check innerLogic
#print axioms bind
end LTF.B.FromTape.Witness.Walk.Bounded
