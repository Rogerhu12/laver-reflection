import LTF.B.FromTape.Under

/-! Transport the witness prefix one binder at a time. The Horn output
at each step is constructed from the child chosen by induction. -/
namespace LTF.B.FromTape.Witness
open LTF.A.Model
open LTF.B.FromTape.Syntax (Formed)
open Source (equal impS negS allS andS exS)
open Translate (Derives guardAt)
variable {M : Type} [Ops M] {B c l d a f : M} {E : M → Prop}

/-- E records joint renaming at depth d to open formulas s and u
under one accumulated guard C. -/
def Env (E : M → Prop) (d f v C s u : M) := E (H.pack 0 [d,f,v,C,s,u])

def Rel (E : M → Prop) (d f v : M) :=
  ∀ C s u, Env E d f v C s u → Under C s u

def initial : M := allS (num 0) (equal (num 0) (num 0))

def Matrices (E : M → Prop) (B c l : M) :=
  ∀ d a f, H.Seen B c l 1 [d,a,f] → Formed f →
    ∃ v, Formed v ∧ Derives (H.pack 4 [a,d,v]) ∧ Rel E d f v

/-- One-step syntax obligations and the implication between the two
natural guards. There is no assumption comparing either block. -/
def Openings (E : M → Prop) (B c l : M) :=
  ∀ d j a z g v, H.Seen B c l 2 [d,pair (S j) a,exS d (andS z g)] →
    H.Seen B c l 2 [S d,pair j a,g] → Formed (andS z g) →
    Derives (H.pack 5 [j,a,S d,v]) → Formed v →
    ∀ C s u, Env E d (exS d (andS z g)) (exS (add d (num 3)) (andS (guardAt d) v)) C s u →
    ∃ x y b e p q t i r k w,
      s = exS x (andS b e) ∧ u = exS y (andS p q) ∧
      Formed (andS b e) ∧ Formed (andS p q) ∧
      Rename y t (negS (andS p q)) (negS (andS k w)) ∧
      lt (allS y (negS (andS p q))) t ∧ lt C t ∧
      Rename t x (negS (andS i r)) (negS (andS b e)) ∧
      FreshFor x (allS t (negS (andS i r))) ∧ Implies i k ∧
      Env E (S d) g v (andS C i) r w

def Matched (E : M → Prop) (d b f : M) :=
  ∃ j a v, b = pair j a ∧ Formed v ∧ Derives (H.pack 5 [j,a,d,v]) ∧ Rel E d f v

private theorem invDef (de : Definable E) (B c l : M) :
    Definable (fun n => lt n l → ∀ d b f, H.Digit B c n (H.pack 2 [d,b,f]) →
      Formed f → Matched E d b f) := by
  have dd := H.digit_def B c
  have dw := Syntax.formed_def (M := M)
  have dr := Translate.derives_def (M := M)
  have di := LTF.B.FromTape.derives_def (M := M)
  unfold Definable Matched Rel Env Under impS H.pack
  simp only [List.foldr]
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply app₂ dd
    | apply app₂ di
    | apply app₁ de
    | apply app₁ dr
    | apply app₁ dw
    | apply dp_lt
    | apply dp_eq
    | apply dp_and
    | apply dp_all
    | apply dp_ex
    | apply dp_imp

variable [IsPA M]

theorem assemble (ok : Translate.Checked B c l) (de : Definable E)
    (leaf : Matrices E B c l) (step : Openings E B c l)
    (seen : H.Seen B c l 2 [d,a,f]) (wf : Formed f) : Matched E d a f := by
  obtain ⟨n,hn,dig⟩ := seen
  let P := fun m => lt m l → ∀ h b w, H.Digit B c m (H.pack 2 [h,b,w]) →
    Formed w → Matched E h b w
  suffices h : P n from h hn d a f dig wf
  apply strong_induction_on n (invDef de B c l)
  intro m ih hm h b w dw hw
  obtain ⟨r,hr,st⟩ := ok m hm
  rw [H.digit_unique hr dw] at st
  obtain ⟨j,p,rfl,edge⟩ := st.block
  rcases edge with ⟨rfl,hp⟩ | ⟨k,g,rfl,hg,rfl⟩
  · obtain ⟨v,hv,dv,rel⟩ := leaf h p w (Source.earlier hm hp) hw
    exact ⟨num 0,p,v,rfl,hv,Translate.start_row dv,rel⟩
  · let z := Translate.Graph.natZ h (S h)
    have ws : Formed (andS z g) := Bottom.inner (Bottom.body (Bottom.inner hw))
    have wg : Formed g := Bottom.inner (children (Bottom.inner ws)).2
    have prev := Source.earlier hm hg
    obtain ⟨i,hi,di⟩ := hg
    obtain ⟨j,q,v,eq,hv,dv,rel⟩ := ih i hi (lt_trans hi hm) (S h) (pair k p) g di wg
    obtain ⟨hj,hq⟩ := pair_inj eq
    subst j q
    refine ⟨S k,p,exS (add h (num 3)) (andS (guardAt h) v),rfl,
      Syntax.ex _ (Syntax.conj (Translate.guardAt_formed h) hv),
      Translate.extend_row (d := h) dv,?_⟩
    intro C s u env
    obtain ⟨x,y,b',e,p',q,t,i',r',k',w',rfl,rfl,hs,ht,rt,ft,fc,rs,fs,ik,child⟩ :=
      step h k p z g v ⟨m,hm,dw⟩ prev ws dv hv C s u env
    have body := rel _ _ _ child
    have wc : Formed C := (children (Bottom.inner body.1)).1
    exact close hs ht rt (Absence.high (Syntax.all _ (Syntax.neg ht)) ft)
      (Absence.high wc fc) rs fs ik body

theorem block (ok : Translate.Checked B c l) (de : Definable E)
    (root : ∀ f v, Formed f → Formed v → Env E (num 0) f v initial f v)
    (leaf : Matrices E B c l) (step : Openings E B c l)
    (seen : H.Seen B c l 2 [num 0,a,f]) (wf : Formed f) :
    ∃ v, Formed v ∧ Ordinary a v ∧ Link f v := by
  obtain ⟨j,p,v,rfl,hv,dv,rel⟩ := assemble ok de leaf step seen wf
  have w := Syntax.eqF (num 0 : M) (num 0)
  have start : Prov (initial : M) := Prov.gen (num 0) (Prov.ax (Logical.reflRule _) w) w
  have h := rel initial f v (root f v wf hv)
  exact ⟨v,hv,Translate.finish_row dv,Prov.mp h.2.2 start h.2.1⟩

#check block
#print axioms block

end LTF.B.FromTape.Witness
