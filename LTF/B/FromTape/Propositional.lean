import LTF.B.FromTape.Unclose

/-! Local Hilbert derivations over arbitrary *internal* formula numbers.
No unbounded list of assumptions is represented externally. Only the
fixed propositional contexts in each derived rule are Lean lists. -/
namespace LTF.B.FromTape
open LTF.A.Model
open Source (impS negS allS)
open WellFormed (fromForm)
open Syntax (Formed)

variable {M : Type} [Ops M] {a b c p o : M}

def Prov (a : M) := ∀ p, Scan.Valid p → ∃ t, Extension Scan.Valid Scan.Has p a t
def Link (a b : M) := Prov (impS a b)
def Implies (a b : M) := Formed a ∧ Formed b ∧ Link a b

theorem prov_def : Definable (Prov (M := M)) := by
  have dv := valid_def (M := M)
  have dh := has_def (M := M)
  unfold Definable Prov Extension
  apply dp_all
  apply dp_imp
  · exact app₁ dv (dt_var 0)
  · apply dp_ex
    apply dp_and
    · exact app₁ dv (dt_var 0)
    · apply dp_and
      · exact app₂ dh (dt_var 0) (dt_var 2)
      · apply dp_all
        exact dp_imp (app₂ dh (dt_var 2) (dt_var 0))
          (app₂ dh (dt_var 1) (dt_var 0))

theorem derives_def : Definable₂ (Implies (M := M)) := by
  have ds := Syntax.formed_def (M := M)
  have dp := prov_def (M := M)
  unfold Definable₂ Implies Link
  apply dp_and
  · exact app₁ ds (dt_var 0)
  · apply dp_and
    · exact app₁ ds (dt_var 1)
    · exact app₁ dp (dPair (dt_const (num 3))
        (dPair (dt_var 0) (dPair (dt_var 1) (dt_const (num 0)))))

variable [IsPA M]

theorem Prov.ax (h : Scan.Ax o a) (w : Formed a) : Prov a := by
  intro p hp
  obtain ⟨t,ok,_⟩ := Scan.ax hp (fromForm w) h
  exact ⟨t,ok⟩

theorem Prov.mp (f : Prov (impS a b)) (g : Prov a) (w : Formed b) : Prov b := by
  intro p hp
  obtain ⟨r,hr,hi,h1⟩ := f p hp
  obtain ⟨s,hs,ha,h2⟩ := g r hr
  obtain ⟨t,⟨ht,hb,h3⟩,_⟩ := Scan.mp hs (fromForm w) ha (h2 _ hi)
  exact ⟨t,ht,hb,fun y hy => h3 y (h2 y (h1 y hy))⟩

theorem Prov.gen (x : M) (g : Prov a) (w : Formed a) : Prov (allS x a) := by
  intro p hp
  obtain ⟨s,hs,ha,h1⟩ := g p hp
  obtain ⟨t,⟨ht,hb,h2⟩,_⟩ := Scan.gen hs (fromForm (Syntax.all x w)) ha
  exact ⟨t,ht,hb,fun y hy => h2 y (h1 y hy)⟩

theorem Link.finish (h : Link a b) (d : Adds p a) (w : Scan.WF b) : Adds p b := by
  obtain ⟨r,⟨hr,ha,h1⟩,_⟩ := d
  obtain ⟨s,hs,hi,h2⟩ := h r hr
  obtain ⟨t,⟨ht,hb,h3⟩,check⟩ := Scan.mp hs w (h2 _ ha) hi
  exact ⟨t,⟨ht,hb,fun y hy => h3 y (h2 y (h1 y hy))⟩,check⟩

theorem children (w : Formed (impS a b)) : Formed a ∧ Formed b := by
  have pairEq {i j k t : M} : pair i j = pair k t ↔ i = k ∧ j = t :=
    ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩
  simpa [Syntax.Shape,Source.IsAtom,Source.equal,Source.member,impS,negS,allS,
    H.pack,pairEq,num_inj,and_assoc] using Syntax.unfolded w

inductive Local : List M → M → Prop where
  | leaf {Γ a} (w : Formed a) (d : Prov a) : Local Γ a
  | hyp {Γ a} (w : Formed a) : Local (a :: Γ) a
  | weak {Γ a} (b : M) : Local Γ a → Local (b :: Γ) a
  | mp {Γ a b} : Local Γ (impS a b) → Local Γ a → Local Γ b

namespace Local
variable {Γ Δ : List M}

theorem form (d : Local Γ a) : Formed a := by
  induction d with
  | leaf h _ => exact h
  | hyp h => exact h
  | weak _ _ ih => exact ih
  | mp _ _ ih _ => exact (children ih).2

theorem k (ha : Formed a) (hb : Formed b) : Local Γ (impS a (impS b a)) := by
  have hw := Syntax.imp ha (Syntax.imp hb ha)
  exact .leaf hw (Prov.ax (Logical.kRule (fromForm ha) (fromForm hb)) hw)

theorem s (ha : Formed a) (hb : Formed b) (hc : Formed c) :
    Local Γ (impS (impS a (impS b c)) (impS (impS a b) (impS a c))) := by
  have hw := Syntax.imp (Syntax.imp ha (Syntax.imp hb hc))
    (Syntax.imp (Syntax.imp ha hb) (Syntax.imp ha hc))
  exact .leaf hw (Prov.ax (Logical.sRule (fromForm ha) (fromForm hb) (fromForm hc)) hw)

theorem contra (ha : Formed a) (hb : Formed b) :
    Local Γ (impS (impS (negS b) (negS a)) (impS a b)) := by
  have hw := Syntax.imp (Syntax.imp (Syntax.neg hb) (Syntax.neg ha)) (Syntax.imp ha hb)
  exact .leaf hw (Prov.ax (Logical.contraRule (fromForm ha) (fromForm hb)) hw)

theorem ident (ha : Formed a) : Local Γ (impS a a) :=
  .mp (.mp (s ha (Syntax.imp ha ha) ha) (k ha (Syntax.imp ha ha))) (k ha ha)

private theorem dischargeAux (d : Local Γ b) :
    ∀ {Δ : List M} {a : M}, Γ = a :: Δ → Formed a → Local Δ (impS a b) := by
  induction d with
  | leaf w d =>
    intro Δ a _ ha
    exact .mp (k w ha) (.leaf w d)
  | hyp w =>
    intro Δ a e ha
    cases e
    exact ident w
  | weak _ d _ =>
    intro Δ a e ha
    cases e
    exact .mp (k d.form ha) d
  | mp d g ih jh =>
    intro Δ a e ha
    exact .mp (.mp (s ha g.form (children d.form).2) (ih e ha)) (jh e ha)

theorem discharge (ha : Formed a) (d : Local (a :: Γ) b) : Local Γ (impS a b) :=
  dischargeAux d rfl ha

private theorem eliminate (d : Local Γ b) : Γ = [] → Prov b := by
  induction d with
  | leaf _ h => exact fun _ => h
  | hyp _ => intro e; cases e
  | weak _ _ _ => intro e; cases e
  | mp d _ ih jh => exact fun e => Prov.mp (ih e) (jh e) (children d.form).2

theorem closed (d : Local [] b) : Prov b := eliminate d rfl

theorem explode (ha : Formed a) (hb : Formed b)
    (n : Local Γ (negS a)) (p : Local Γ a) : Local Γ b :=
  .mp (.mp (contra ha hb) (.mp (k (Syntax.neg ha) (Syntax.neg hb)) n)) p

theorem dne (ha : Formed a) : Local Γ (impS (negS (negS a)) a) := by
  have hn := Syntax.neg ha
  have hd := Syntax.neg hn
  exact discharge hd (.mp (.mp (contra hd ha)
    (discharge hn (explode hn (Syntax.neg hd) (.weak _ (.hyp hd)) (.hyp hn)))) (.hyp hd))

theorem dni (ha : Formed a) : Local Γ (impS a (negS (negS a))) :=
  .mp (contra ha (Syntax.neg (Syntax.neg ha))) (dne (Syntax.neg ha))

theorem turn (ha : Formed a) (hb : Formed b) (f : Local Γ (impS a b)) :
    Local Γ (impS (negS b) (negS a)) :=
  .mp (contra (Syntax.neg hb) (Syntax.neg ha))
    (discharge (Syntax.neg (Syntax.neg ha))
      (.mp (dni hb) (.mp (.weak _ f) (.mp (dne ha) (.hyp (Syntax.neg (Syntax.neg ha)))))))

end Local

namespace Implies
variable {d : M}

theorem refl (ha : Formed a) : Implies a a := ⟨ha,ha,(Local.ident ha).closed⟩

theorem trans (ab : Implies a b) (bc : Implies b c) : Implies a c := by
  obtain ⟨wa,wb,f⟩ := ab
  obtain ⟨_,wc,g⟩ := bc
  exact ⟨wa,wc,(Local.discharge wa (.mp (.leaf (Syntax.imp wb wc) g)
    (.mp (.leaf (Syntax.imp wa wb) f) (.hyp wa)))).closed⟩

theorem neg (ab : Implies a b) : Implies (negS b) (negS a) := by
  obtain ⟨wa,wb,f⟩ := ab
  exact ⟨Syntax.neg wb,Syntax.neg wa,
    (Local.turn wa wb (.leaf (Syntax.imp wa wb) f)).closed⟩

theorem imp (ca : Implies c a) (bd : Implies b d) : Implies (impS a b) (impS c d) := by
  obtain ⟨wc,wa,f⟩ := ca
  obtain ⟨wb,wd,g⟩ := bd
  have wab := Syntax.imp wa wb
  exact ⟨wab,Syntax.imp wc wd,(Local.discharge wab (Local.discharge wc
    (.mp (.leaf (Syntax.imp wb wd) g) (.mp (.weak _ (.hyp wab))
      (.mp (.leaf (Syntax.imp wc wa) f) (.hyp wc)))))).closed⟩

theorem dne (ha : Formed a) : Implies (negS (negS a)) a :=
  ⟨Syntax.neg (Syntax.neg ha),ha,(Local.dne ha).closed⟩

end Implies
end LTF.B.FromTape
